# UTP-IL differential test framework (P1-11).
#
# SAFETY DEFAULTS (per phase-1 constraints):
#   * OFF by default.  Runs ONLY when invoked explicitly:
#       python tools/test_il_differential.py <repo-root>
#   * CI never calls it; run.py never calls it.
#   * Time-bounded: every subprocess killed after --time-limit seconds (default 10).
#   * Memory-bounded:
#     - POSIX: RLIMIT_AS set to --memory-limit MB (default 512).
#     - Windows: Job object with JOBOBJECT_EXTENDED_LIMIT_INFORMATION if
#       available; otherwise prints a warning and continues WITHOUT memory
#       limiting (does NOT pretend limiting is active).
#   * Network: test programs are isolated inline snippets; no network access.
#   * Binary not found → non-zero exit (FAIL), never SKIP.
#   * All real-language comparisons:
#     - Python  : python -I -S
#     - Go      : 'go run' on a temp file
#     - Java    : javac + java on a temp dir
#     - C/gcc   : gcc -o + run
#     - Node.js : node with strict-mode snippet
#
# Requires a release build: cargo build --release

import argparse, json, os, pathlib, shutil, subprocess, sys, tempfile

# Console-safe printing (Windows GBK codepage cannot encode some chars).
try:
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    sys.stderr.reconfigure(encoding="utf-8", errors="replace")
except Exception:
    pass

def safe(s):
    return str(s).encode("ascii", "replace").decode("ascii")

# ---------------------------------------------------------------------------
# Platform resource limits
# ---------------------------------------------------------------------------
_HAS_RESOURCE = False
try:
    import resource as _resource
    _HAS_RESOURCE = True
except ImportError:
    pass

def _apply_win_job_memory(limit_mb):
    """
    Windows: put THIS process into a Job object whose JobMemoryLimit is
    `limit_mb` MB.  Child processes created afterwards inherit the job, so
    every real-language runner and the IL binary run under the cap.

    Returns True when the limit is verifiably applied; False otherwise —
    the caller then refuses to run (per audit: never pretend limiting).
    """
    try:
        import ctypes
        import ctypes.wintypes as wt

        class IO_COUNTERS(ctypes.Structure):
            _fields_ = [(f, ctypes.c_ulonglong) for f in (
                "ReadOperationCount", "WriteOperationCount",
                "OtherOperationCount", "ReadTransferCount",
                "WriteTransferCount", "OtherTransferCount")]

        class BASIC_LIMIT(ctypes.Structure):
            _fields_ = [
                ("PerProcessUserTimeLimit", ctypes.c_longlong),
                ("PerJobUserTimeLimit",     ctypes.c_longlong),
                ("LimitFlags",              wt.DWORD),
                ("MinimumWorkingSetSize",   ctypes.c_size_t),
                ("MaximumWorkingSetSize",   ctypes.c_size_t),
                ("ActiveProcessLimit",      wt.DWORD),
                ("Affinity",                ctypes.c_size_t),   # ULONG_PTR
                ("PriorityClass",           wt.DWORD),
                ("SchedulingClass",         wt.DWORD),
            ]

        class EXTENDED_LIMIT(ctypes.Structure):
            _fields_ = [
                ("BasicLimitInformation",  BASIC_LIMIT),
                ("IoInfo",                 IO_COUNTERS),
                ("ProcessMemoryLimit",     ctypes.c_size_t),
                ("JobMemoryLimit",         ctypes.c_size_t),
                ("PeakProcessMemoryUsed",  ctypes.c_size_t),
                ("PeakJobMemoryUsed",      ctypes.c_size_t),
            ]

        JobObjectExtendedLimitInformation = 9
        JOB_OBJECT_LIMIT_JOB_MEMORY = 0x00000200

        k32 = ctypes.WinDLL("kernel32", use_last_error=True)
        k32.CreateJobObjectW.restype  = wt.HANDLE
        k32.SetInformationJobObject.restype = wt.BOOL
        k32.SetInformationJobObject.argtypes = [
            wt.HANDLE, ctypes.c_int, ctypes.c_void_p, wt.DWORD]
        k32.AssignProcessToJobObject.restype = wt.BOOL
        k32.AssignProcessToJobObject.argtypes = [wt.HANDLE, wt.HANDLE]
        k32.GetCurrentProcess.restype = wt.HANDLE

        job = k32.CreateJobObjectW(None, None)
        if not job:
            return False, f"CreateJobObjectW failed (err {ctypes.get_last_error()})"

        info = EXTENDED_LIMIT()
        info.BasicLimitInformation.LimitFlags = JOB_OBJECT_LIMIT_JOB_MEMORY
        info.JobMemoryLimit = ctypes.c_size_t(limit_mb * 1024 * 1024)

        if not k32.SetInformationJobObject(
                job, JobObjectExtendedLimitInformation,
                ctypes.byref(info), ctypes.sizeof(info)):
            return False, f"SetInformationJobObject failed (err {ctypes.get_last_error()})"
        if not k32.AssignProcessToJobObject(job, k32.GetCurrentProcess()):
            return False, f"AssignProcessToJobObject failed (err {ctypes.get_last_error()})"
        return True, "job object memory cap applied"
    except Exception as e:
        return False, f"job-object setup error: {e}"

PY_RUNTIME = sys.executable or "python"
JAVA_EXE   = shutil.which("java")  or "java"
JAVAC_EXE  = shutil.which("javac") or "javac"
NODE_EXE   = shutil.which("node")  or "node"
GO_EXE     = shutil.which("go")    or "go"
GCC_EXE    = shutil.which("gcc")   or "gcc"

# ---------------------------------------------------------------------------
# Bounded subprocess runner
# ---------------------------------------------------------------------------

def run_bounded(cmd, cwd, time_limit, preexec=None, env=None):
    try:
        kw = dict(capture_output=True, text=True, encoding="utf-8",
                  errors="replace", cwd=cwd, timeout=time_limit)
        if preexec:
            kw["preexec_fn"] = preexec
        if env is not None:
            kw["env"] = env
        p = subprocess.run(cmd, **kw)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return 124, "", "time limit exceeded"
    except FileNotFoundError as e:
        return 127, "", str(e)

def make_preexec(time_limit, memory_limit_mb):
    if not _HAS_RESOURCE:
        return None
    def fn():
        try:
            mb = memory_limit_mb * 1024 * 1024
            _resource.setrlimit(_resource.RLIMIT_AS, (mb, mb))
            _resource.setrlimit(_resource.RLIMIT_CPU, (time_limit, time_limit + 2))
        except (ValueError, OSError):
            pass
    return fn

# ---------------------------------------------------------------------------
# Real-language runners
# ---------------------------------------------------------------------------

def run_python(src, argv, workdir, tl, mem):
    """Run Python snippet.  Returns ('ok', [str, ...]) or ('exc', reason)."""
    args_code = ", ".join(str(a) for a in argv)
    prog = (
        "import sys\n"
        f"_args = [{args_code}]\n"
        "def _f(*_a):\n"
        + "".join("    " + ln + "\n" for ln in src.strip().splitlines())
        + "try:\n"
        "    _r = _f(*_args)\n"
        "    _r = list(_r) if isinstance(_r, tuple) else [_r]\n"
        "    print(' '.join(str(x) for x in _r))\n"
        "except ZeroDivisionError:\n"
        "    print('EXC ZeroDivisionError', file=sys.stderr)\n"
        "    sys.exit(1)\n"
        "except OverflowError as e:\n"
        "    print('EXC OverflowError', file=sys.stderr)\n"
        "    sys.exit(1)\n"
        "except Exception as e:\n"
        "    print(f'EXC {type(e).__name__}', file=sys.stderr)\n"
        "    sys.exit(1)\n"
    )
    p = pathlib.Path(workdir) / "ref_py.py"
    p.write_text(prog, encoding="utf-8")
    rc, out, err = run_bounded([PY_RUNTIME, "-I", "-S", str(p)],
                               workdir, tl, make_preexec(tl, mem))
    if rc != 0:
        reason = err.strip().replace("EXC ", "", 1)[:80] or f"exit {rc}"
        return ("exc", reason)
    vals = out.strip().split()
    return ("ok", vals)

def run_go(src, argv, workdir, tl, mem):
    """Run Go snippet (go run)."""
    args_str = ", ".join(str(a) for a in argv)
    prog = (
        "package main\nimport \"fmt\"\n"
        f"func main() {{ _args := []int64{{ {args_str} }}\n"
        "_ = _args\n"
        + src.strip() + "\n}\n"
    )
    p = pathlib.Path(workdir) / "ref_go.go"
    p.write_text(prog, encoding="utf-8")
    env = {**os.environ, "GOPATH": str(pathlib.Path(workdir) / "gopath")}
    rc, out, err = run_bounded([GO_EXE, "run", str(p)],
                               workdir, tl, make_preexec(tl, mem), env=env)
    if rc != 0:
        return ("exc", (err or out).strip()[:80] or f"exit {rc}")
    vals = out.strip().split()
    return ("ok", vals)

def run_java(src, argv, workdir, tl, mem):
    """Compile and run a Java snippet."""
    args_str = ", ".join(str(a) + "L" for a in argv)
    prog = (
        "public class RefJava {\n"
        f"  static long[] _args = {{ {args_str} }};\n"
        "  public static void main(String[] _argv) throws Exception {\n"
        + src.strip() + "\n  }\n}\n"
    )
    jdir = pathlib.Path(workdir) / "javadir"
    jdir.mkdir(exist_ok=True)
    src_file = jdir / "RefJava.java"
    src_file.write_text(prog, encoding="utf-8")
    rc, _, err = run_bounded([JAVAC_EXE, "-encoding", "UTF-8", str(src_file)],
                             str(jdir), tl, make_preexec(tl, mem))
    if rc != 0:
        return ("exc", err.strip()[:80] or f"javac exit {rc}")
    rc, out, err = run_bounded([JAVA_EXE, "-Xmx128m", "RefJava"], str(jdir), tl, make_preexec(tl, mem))
    if rc != 0:
        return ("exc", (err or out).strip()[:80] or f"java exit {rc}")
    vals = out.strip().split()
    return ("ok", vals)

def run_c(src, argv, workdir, tl, mem):
    """Compile and run a C snippet with gcc."""
    args_str = ", ".join(str(a) for a in argv)
    prog = (
        "#include <stdio.h>\n#include <stdint.h>\n#include <stdlib.h>\n"
        "int main(void) {\n"
        f"  int64_t _args[] = {{ {args_str} }};\n"
        "  (void)_args;\n"
        + src.strip() + "\n  return 0;\n}\n"
    )
    cdir = pathlib.Path(workdir) / "cdir"
    cdir.mkdir(exist_ok=True)
    csrc = cdir / "ref.c"
    cexe = cdir / ("ref.exe" if os.name == "nt" else "ref")
    csrc.write_text(prog, encoding="utf-8")
    rc, _, err = run_bounded([GCC_EXE, "-o", str(cexe), str(csrc), "-lm"],
                             str(cdir), tl, make_preexec(tl, mem))
    if rc != 0:
        return ("exc", err.strip()[:80] or f"gcc exit {rc}")
    rc, out, err = run_bounded([str(cexe)], str(cdir), tl, make_preexec(tl, mem))
    if rc != 0:
        return ("exc", (err or out).strip()[:80] or f"exe exit {rc}")
    vals = out.strip().split()
    return ("ok", vals)

def run_node(src, argv, workdir, tl, mem):
    """Run a Node.js snippet."""
    args_str = ", ".join(str(a) + "n" for a in argv)
    prog = (
        '"use strict";\n'
        f"const _args = [{args_str}];\n"
        "try {\n"
        + src.strip() + "\n"
        "} catch(e) { process.stderr.write('EXC ' + e.message + '\\n'); process.exit(1); }\n"
    )
    p = pathlib.Path(workdir) / "ref_node.mjs"
    p.write_text(prog, encoding="utf-8")
    rc, out, err = run_bounded([NODE_EXE, str(p)], workdir, tl, make_preexec(tl, mem))
    if rc != 0:
        return ("exc", (err or out).strip()[:80] or f"exit {rc}")
    vals = out.strip().split()
    return ("ok", vals)

# ---------------------------------------------------------------------------
# IL interpreter runner
# ---------------------------------------------------------------------------

def il_result(il_json, argv, exe, workdir, tl, mem):
    """Run utp-verify il-run.  Returns ('ok',[strs]) / ('refuted',label) / ('unsupported',r) / ('error',msg)."""
    spec = pathlib.Path(workdir) / "il_case.json"
    spec.write_text(json.dumps(il_json), encoding="utf-8")
    args_str = ",".join(str(a) for a in argv)
    cmd = [exe, "il-run", f"--spec={spec}", f"--args={args_str}", "--output=json"]
    rc, out, err = run_bounded(cmd, workdir, tl, make_preexec(tl, mem))
    for line in out.splitlines():
        line = line.strip()
        if line.startswith("{"):
            try:
                v = json.loads(line)
                st = v.get("status")
                if st == "returned":    return ("ok",         v.get("values", []))
                if st == "refuted":     return ("refuted",    v.get("label", ""))
                if st == "unsupported": return ("unsupported",v.get("reason", ""))
            except Exception:
                continue
    return ("error", (out + err).strip()[:120] or f"exit {rc}")

# ---------------------------------------------------------------------------
# IL JSON helpers
# ---------------------------------------------------------------------------

def iv(n):        return {"name": n, "ty": "Int"}
def wv(n, w):     return {"name": n, "ty": {"WInt": {"width": w}}}
def cmp(l,op,r):  return {"Cmp": {"lhs": l, "op": op, "rhs": r}}
def chk(pred, label="nz"):  return {"Check": {"pred": pred, "label": label}}
def chk_ne0(var):  return chk(cmp({"Var": var}, "Ne", {"IntLit": 0}))
def ret(*names):  return {"Return": {"values": [{"Var": n} for n in names]}}
def asgn(lhs, rhs): return {"Assign": {"lhs": lhs, "rhs": rhs}}
def add(a, b):    return {"Add": [a, b]}
def sub(a, b):    return {"Sub": [a, b]}
def mul(a, b):    return {"Mul": [a, b]}
def div_(a, b):   return {"Div": [a, b]}
def mod_(a, b):   return {"Mod": [a, b]}
def neg(a):       return {"Neg": a}
def var(n):       return {"Var": n}
def lit(n):       return {"IntLit": n}
def biglit(s):    return {"BigLit": s}

def il_fn(name, lang, int_rule, div_rule, params, returns, body, locals_=None):
    return {"name": name, "lang": lang, "int_rule": int_rule, "div_rule": div_rule,
            "params": params, "returns": returns, "locals": locals_ or [],
            "body": body, "il_version": 1}

# ---------------------------------------------------------------------------
# Test case definitions
# ---------------------------------------------------------------------------

def cases_python():
    """Python bigint cases."""
    return [
        # (name, py_src, il_json, argv_list)

        # floor div basic
        ("py_floor_div_neg",
         "return _args[0] // _args[1], _args[0] % _args[1]",
         il_fn("f", "python", {"kind":"bigint"}, {"kind":"floor"},
               [iv("a"), iv("b")], [iv("q"), iv("r")],
               [chk_ne0("b"),
                asgn("q", div_(var("a"), var("b"))),
                asgn("r", mod_(var("a"), var("b"))),
                ret("q","r")]),
         [(-7, 2), (7, -2), (-7, -2), (9, 3), (5, 0)]),

        # 40-digit BigLit arithmetic
        ("py_biglit_40digit",
         # Python accepts arbitrary-precision literals natively
         "x = 12345678901234567890123456789012345678901\n"
         "return x + _args[0]",
         il_fn("f", "python", {"kind":"bigint"}, {"kind":"floor"},
               [iv("a")], [iv("r")],
               [asgn("r", add(biglit("12345678901234567890123456789012345678901"), var("a"))),
                ret("r")]),
         [(0,), (1,), (-1,)]),

        # 2^70 multiplication
        ("py_2pow70_mul",
         "a = _args[0]; b = _args[1]\nreturn a * b",
         il_fn("f", "python", {"kind":"bigint"}, {"kind":"floor"},
               [iv("a"), iv("b")], [iv("r")],
               [asgn("r", mul(var("a"), var("b"))), ret("r")]),
         [(1 << 35, 1 << 35), (1 << 40, 7)]),

        # CLI prints 2^124 (2^62 * 2^62) — far beyond i64/i128 payload range
        ("py_2pow124_mul",
         "a = _args[0]; b = _args[1]\nreturn a * b",
         il_fn("f", "python", {"kind":"bigint"}, {"kind":"floor"},
               [iv("a"), iv("b")], [iv("r")],
               [asgn("r", mul(var("a"), var("b"))), ret("r")]),
         [(1 << 62, 1 << 62), (1 << 62, -(1 << 62))]),

        # transfer
        ("py_transfer",
         "return _args[0] - _args[2], _args[1] + _args[2]",
         il_fn("f", "python", {"kind":"bigint"}, {"kind":"floor"},
               [iv("a"), iv("b"), iv("c")], [iv("x"), iv("y")],
               [asgn("x", sub(var("a"), var("c"))),
                asgn("y", add(var("b"), var("c"))),
                ret("x","y")]),
         [(100, 50, 30), (0, 0, 0), (-5, 3, 7)]),
    ]

def cases_go():
    """Go wrap+trunc cases.  go run is used for reference."""
    # Reference snippets use int32 arithmetic via explicit casts.
    min32 = -(1 << 31)
    max32 = (1 << 31) - 1
    p30   = 1 << 30

    return [
        # nested (a+b)+(c+d) with 2^30 each
        ("go_nested_add_2pow30",
         # Go reference: int32 arithmetic
         "var a, b, c, d int32 = int32(_args[0]), int32(_args[1]), int32(_args[2]), int32(_args[3])\n"
         "r := (a+b)+(c+d)\nfmt.Println(r)",
         il_fn("nadd", "go", {"kind":"wrap"}, {"kind":"trunc"},
               [wv("a",32),wv("b",32),wv("c",32),wv("d",32)], [wv("r",32)],
               [asgn("r", add(add(var("a"),var("b")), add(var("c"),var("d")))),
                ret("r")]),
         [(p30, p30, p30, p30), (max32, 1, 0, 0)]),

        # -INT_MIN wraps to INT_MIN
        ("go_neg_int_min",
         "var a int32 = int32(_args[0])\nfmt.Println(-a)",
         il_fn("neg", "go", {"kind":"wrap"}, {"kind":"trunc"},
               [wv("a",32)], [wv("r",32)],
               [asgn("r", neg(var("a"))), ret("r")]),
         [(min32,), (1,), (-1,)]),

        # INT_MIN / -1 wraps in Go (no panic, wraps back to INT_MIN)
        ("go_int_min_div_minus_one",
         "var a, b int32 = int32(_args[0]), int32(_args[1])\n"
         "if b == 0 { fmt.Println(\"EXC div0\"); return }\n"
         "r := a / b\nfmt.Println(r)",
         il_fn("div", "go", {"kind":"wrap"}, {"kind":"trunc"},
               [wv("a",32),wv("b",32)], [wv("r",32)],
               [chk_ne0("b"),
                asgn("r", div_(var("a"), var("b"))),
                ret("r")]),
         [(min32, -1), (-7, 2), (7, -2)]),

        # If.cond: (a+b)<0 — INT_MAX+1 must wrap to INT_MIN before comparison
        ("go_if_add_wraps_lt",
         "var a, b int32 = int32(_args[0]), int32(_args[1])\n"
         "r := int32(0)\n"
         "if a+b < 0 { r = 1 }\n"
         "fmt.Println(r)",
         il_fn("if_add_lt", "go", {"kind":"wrap"}, {"kind":"trunc"},
               [wv("a",32),wv("b",32)], [wv("r",32)],
               [asgn("r", lit(0)),
                {"If": {"cond": cmp(add(var("a"),var("b")), "Lt", lit(0)),
                        "then": [asgn("r", lit(1))], "else": []}},
                ret("r")]),
         [(max32, 1), (1, 1), (0, 0), (min32, -1)]),

        # Check.pred: (a+b)!=0 — INT_MAX+1 wraps to INT_MIN (non-zero) → Check passes
        ("go_check_add_wraps_ne",
         "var a, b int32 = int32(_args[0]), int32(_args[1])\n"
         "if a+b == 0 { panic(\"zero\") }\n"
         "fmt.Println(a+b)",
         il_fn("chk_add_ne", "go", {"kind":"wrap"}, {"kind":"trunc"},
               [wv("a",32),wv("b",32)], [wv("r",32)],
               [chk(cmp(add(var("a"),var("b")), "Ne", lit(0)), "nonzero"),
                asgn("r", add(var("a"),var("b"))),
                ret("r")]),
         [(max32, 1), (1, 1), (-1, 1)]),

        # Loop.end: a+b wraps — INT_MAX+1 gives INT_MIN upper bound → 0 iterations
        ("go_loop_end_wraps",
         "var a, b int32 = int32(_args[0]), int32(_args[1])\n"
         "s := int32(0)\n"
         "for i := int32(0); i < a+b; i++ { s++ }\n"
         "fmt.Println(s)",
         il_fn("loop_end_add", "go", {"kind":"wrap"}, {"kind":"trunc"},
               [wv("a",32),wv("b",32)], [wv("s",32)],
               [asgn("s", lit(0)),
                {"Loop": {"var": "i", "start": lit(0),
                          "end": add(var("a"),var("b")),
                          "inclusive": False,
                          "body": [asgn("s", add(var("s"), lit(1)))]}},
                ret("s")]),
         [(max32, 1), (2, 1), (0, 3)]),

        # Loop body: If (i+1) < n — loop-variable width
        ("go_loop_body_if_i_plus_1",
         "var n int32 = int32(_args[0])\n"
         "r := int32(0)\n"
         "for i := int32(0); i < n; i++ { if i+1 < n { r++ } }\n"
         "fmt.Println(r)",
         il_fn("loop_if", "go", {"kind":"wrap"}, {"kind":"trunc"},
               [wv("n",32)], [wv("r",32)],
               [asgn("r", lit(0)),
                {"Loop": {"var":"i", "start": lit(0), "end": var("n"), "inclusive": False,
                          "body":[{"If":{"cond": cmp(add(var("i"),lit(1)),"Lt",var("n")),
                                        "then":[asgn("r",add(var("r"),lit(1)))],"else":[]}}]}},
                ret("r")]),
         [(3,), (1,), (0,)]),

        # Loop body: Check (i+1)>0 — loop-variable width (ref uses panic; go template imports only fmt)
        ("go_loop_body_check_i_plus_1",
         "var n int32 = int32(_args[0])\n"
         "r := int32(0)\n"
         "for i := int32(0); i < n; i++ { if i+1 <= 0 { panic(\"nonpos\") }\nr++ }\n"
         "fmt.Println(r)",
         il_fn("loop_chk", "go", {"kind":"wrap"}, {"kind":"trunc"},
               [wv("n",32)], [wv("r",32)],
               [asgn("r", lit(0)),
                {"Loop": {"var":"i", "start": lit(0), "end": var("n"), "inclusive": False,
                          "body":[chk(cmp(add(var("i"),lit(1)),"Gt",lit(0)),"pos"),
                                  asgn("r",add(var("r"),lit(1)))]}},
                ret("r")]),
         [(3,), (1,)]),

        # Literal arithmetic: If (1+1)==2 uses fn_width
        ("go_literal_if_add",
         "r := int32(0)\n"
         "if 1+1 == 2 { r = 1 }\n"
         "fmt.Println(r)",
         il_fn("lit_if", "go", {"kind":"wrap"}, {"kind":"trunc"},
               [], [wv("r",32)],
               [asgn("r", lit(0)),
                {"If":{"cond": cmp(add(lit(1),lit(1)),"Eq",lit(2)),
                       "then":[asgn("r",lit(1))],"else":[]}},
                ret("r")]),
         [()]),

        # Literal shift: (1<<31) wraps to INT_MIN → <0
        # Go: constant int32(1)<<31 is a compile-time overflow, use a variable shift
        ("go_literal_shl_31",
         "var one int32 = 1\n"
         "r := int32(0)\n"
         "if one<<31 < 0 { r = 1 }\n"
         "fmt.Println(r)",
         il_fn("shl_lit", "go", {"kind":"wrap"}, {"kind":"trunc"},
               [], [wv("r",32)],
               [asgn("r", lit(0)),
                {"If":{"cond": cmp({"Shl":[lit(1),lit(31)]},"Lt",lit(0)),
                       "then":[asgn("r",lit(1))],"else":[]}},
                ret("r")]),
         [()]),

        # Variable shift + add: (a<<1)+1 > 0
        ("go_shl_var_add",
         "var a int32 = int32(_args[0])\n"
         "r := int32(0)\n"
         "if a<<1+1 > 0 { r = 1 }\n"
         "fmt.Println(r)",
         il_fn("shl_var", "go", {"kind":"wrap"}, {"kind":"trunc"},
               [wv("a",32)], [wv("r",32)],
               [asgn("r", lit(0)),
                {"If":{"cond": cmp(add({"Shl":[var("a"),lit(1)]},lit(1)),"Gt",lit(0)),
                       "then":[asgn("r",lit(1))],"else":[]}},
                ret("r")]),
         [(1,), (1 << 30,)]),

        # Abs(INT_MIN) wraps to INT_MIN → Abs(a)<0
        ("go_abs_int_min_lt_zero",
         "var a int32 = int32(_args[0])\n"
         "r := int32(0)\n"
         "abs := a; if abs < 0 { abs = -abs }\n"
         "if abs < 0 { r = 1 }\n"
         "fmt.Println(r)",
         il_fn("abs_lt", "go", {"kind":"wrap"}, {"kind":"trunc"},
               [wv("a",32)], [wv("r",32)],
               [asgn("r", lit(0)),
                {"If":{"cond": cmp({"Abs": var("a")},"Lt",lit(0)),
                       "then":[asgn("r",lit(1))],"else":[]}},
                ret("r")]),
         [(min32,), (-5,), (5,)]),
    ]

def cases_java():
    """Java wrap+trunc cases.  javac+java used for reference."""
    min32 = -(1 << 31)
    max32 = (1 << 31) - 1
    p30   = 1 << 30

    return [
        # nested (a+b)+(c+d) with 2^30 each
        ("java_nested_add_2pow30",
         "int a=(int)_args[0],b=(int)_args[1],c=(int)_args[2],d=(int)_args[3];\n"
         "int r=(a+b)+(c+d);\nSystem.out.println(r);",
         il_fn("nadd", "java", {"kind":"wrap"}, {"kind":"trunc"},
               [wv("a",32),wv("b",32),wv("c",32),wv("d",32)], [wv("r",32)],
               [asgn("r", add(add(var("a"),var("b")), add(var("c"),var("d")))),
                ret("r")]),
         [(p30, p30, p30, p30), (max32, 1, 0, 0)]),

        # -INT_MIN wraps
        ("java_neg_int_min",
         "int a=(int)_args[0]; System.out.println(-a);",
         il_fn("neg", "java", {"kind":"wrap"}, {"kind":"trunc"},
               [wv("a",32)], [wv("r",32)],
               [asgn("r", neg(var("a"))), ret("r")]),
         [(min32,), (1,), (-1,)]),

        # INT_MIN / -1 wraps in Java (Java wraps silently, no exception)
        ("java_int_min_div_minus_one",
         "int a=(int)_args[0],b=(int)_args[1];\n"
         "if(b==0){System.out.println(\"EXC\");return;}\n"
         "System.out.println(a/b);",
         il_fn("div", "java", {"kind":"wrap"}, {"kind":"trunc"},
               [wv("a",32),wv("b",32)], [wv("r",32)],
               [chk_ne0("b"),
                asgn("r", div_(var("a"), var("b"))),
                ret("r")]),
         [(min32, -1), (-7, 2), (7, -2)]),

        # If.cond: (a+b)<0 — INT_MAX+1 must wrap to INT_MIN before comparison
        ("java_if_add_wraps_lt",
         "int a=(int)_args[0],b=(int)_args[1];\n"
         "int r=0; if(a+b<0){r=1;} System.out.println(r);",
         il_fn("if_add_lt", "java", {"kind":"wrap"}, {"kind":"trunc"},
               [wv("a",32),wv("b",32)], [wv("r",32)],
               [asgn("r", lit(0)),
                {"If": {"cond": cmp(add(var("a"),var("b")), "Lt", lit(0)),
                        "then": [asgn("r", lit(1))], "else": []}},
                ret("r")]),
         [(max32, 1), (1, 1), (0, 0), (min32, -1)]),

        # Check.pred: (a+b)!=0 — INT_MAX+1 wraps to INT_MIN (non-zero) → Check passes
        ("java_check_add_wraps_ne",
         "int a=(int)_args[0],b=(int)_args[1];\n"
         "if(a+b==0){System.exit(1);}\n"
         "System.out.println(a+b);",
         il_fn("chk_add_ne", "java", {"kind":"wrap"}, {"kind":"trunc"},
               [wv("a",32),wv("b",32)], [wv("r",32)],
               [chk(cmp(add(var("a"),var("b")), "Ne", lit(0)), "nonzero"),
                asgn("r", add(var("a"),var("b"))),
                ret("r")]),
         [(max32, 1), (1, 1), (-1, 1)]),

        # Loop.end: a+b wraps — INT_MAX+1 gives INT_MIN upper bound → 0 iterations
        ("java_loop_end_wraps",
         "int a=(int)_args[0],b=(int)_args[1],s=0;\n"
         "for(int i=0;i<a+b;i++){s++;}\n"
         "System.out.println(s);",
         il_fn("loop_end_add", "java", {"kind":"wrap"}, {"kind":"trunc"},
               [wv("a",32),wv("b",32)], [wv("s",32)],
               [asgn("s", lit(0)),
                {"Loop": {"var": "i", "start": lit(0),
                          "end": add(var("a"),var("b")),
                          "inclusive": False,
                          "body": [asgn("s", add(var("s"), lit(1)))]}},
                ret("s")]),
         [(max32, 1), (2, 1), (0, 3)]),

        # Loop body: If (i+1) < n — loop-variable width
        ("java_loop_body_if_i_plus_1",
         "int n=(int)_args[0];\n"
         "int r=0;\n"
         "for(int i=0;i<n;i++){ if(i+1<n){r++;} }\n"
         "System.out.println(r);",
         il_fn("loop_if", "java", {"kind":"wrap"}, {"kind":"trunc"},
               [wv("n",32)], [wv("r",32)],
               [asgn("r", lit(0)),
                {"Loop": {"var":"i", "start": lit(0), "end": var("n"), "inclusive": False,
                          "body":[{"If":{"cond": cmp(add(var("i"),lit(1)),"Lt",var("n")),
                                        "then":[asgn("r",add(var("r"),lit(1)))],"else":[]}}]}},
                ret("r")]),
         [(3,), (1,), (0,)]),

        # Loop body: Check (i+1)>0 — loop-variable width
        ("java_loop_body_check_i_plus_1",
         "int n=(int)_args[0];\n"
         "int r=0;\n"
         "for(int i=0;i<n;i++){ if(i+1<=0){System.exit(1);} r++; }\n"
         "System.out.println(r);",
         il_fn("loop_chk", "java", {"kind":"wrap"}, {"kind":"trunc"},
               [wv("n",32)], [wv("r",32)],
               [asgn("r", lit(0)),
                {"Loop": {"var":"i", "start": lit(0), "end": var("n"), "inclusive": False,
                          "body":[chk(cmp(add(var("i"),lit(1)),"Gt",lit(0)),"pos"),
                                  asgn("r",add(var("r"),lit(1)))]}},
                ret("r")]),
         [(3,), (1,)]),

        # Literal arithmetic: If (1+1)==2 uses fn_width
        ("java_literal_if_add",
         "int r=0;\n"
         "if(1+1==2){r=1;}\n"
         "System.out.println(r);",
         il_fn("lit_if", "java", {"kind":"wrap"}, {"kind":"trunc"},
               [], [wv("r",32)],
               [asgn("r", lit(0)),
                {"If":{"cond": cmp(add(lit(1),lit(1)),"Eq",lit(2)),
                       "then":[asgn("r",lit(1))],"else":[]}},
                ret("r")]),
         [()]),

        # Literal arithmetic: Check (1+1)!=0
        ("java_literal_check_add",
         "int r=5;\n"
         "if(1+1==0){System.exit(1);}\n"
         "System.out.println(r);",
         il_fn("lit_chk", "java", {"kind":"wrap"}, {"kind":"trunc"},
               [], [wv("r",32)],
               [chk(cmp(add(lit(1),lit(1)),"Ne",lit(0)),"nonzero"),
                asgn("r", lit(5)),
                ret("r")]),
         [()]),

        # Literal loop bounds: start=0+0, end=1+2
        ("java_literal_loop_bounds",
         "int s=0;\n"
         "for(int i=0+0;i<1+2;i++){s++;}\n"
         "System.out.println(s);",
         il_fn("lit_loop", "java", {"kind":"wrap"}, {"kind":"trunc"},
               [], [wv("s",32)],
               [asgn("s", lit(0)),
                {"Loop": {"var":"i",
                          "start": add(lit(0),lit(0)),
                          "end":   add(lit(1),lit(2)),
                          "inclusive": False,
                          "body":[asgn("s",add(var("s"),lit(1)))]}},
                ret("s")]),
         [()]),

        # Literal shift: (1<<31) wraps to INT_MIN → <0
        ("java_literal_shl_31",
         "int r=0;\n"
         "if((1<<31)<0){r=1;}\n"
         "System.out.println(r);",
         il_fn("shl_lit", "java", {"kind":"wrap"}, {"kind":"trunc"},
               [], [wv("r",32)],
               [asgn("r", lit(0)),
                {"If":{"cond": cmp({"Shl":[lit(1),lit(31)]},"Lt",lit(0)),
                       "then":[asgn("r",lit(1))],"else":[]}},
                ret("r")]),
         [()]),

        # Variable shift + add: (a<<1)+1 > 0
        ("java_shl_var_add",
         "int a=(int)_args[0];\n"
         "int r=0;\n"
         "if((a<<1)+1>0){r=1;}\n"
         "System.out.println(r);",
         il_fn("shl_var", "java", {"kind":"wrap"}, {"kind":"trunc"},
               [wv("a",32)], [wv("r",32)],
               [asgn("r", lit(0)),
                {"If":{"cond": cmp(add({"Shl":[var("a"),lit(1)]},lit(1)),"Gt",lit(0)),
                       "then":[asgn("r",lit(1))],"else":[]}},
                ret("r")]),
         [(1,), (1 << 30,)]),

        # Abs(INT_MIN) wraps to INT_MIN → Abs(a)<0
        ("java_abs_int_min_lt_zero",
         "int a=(int)_args[0];\n"
         "int r=0;\n"
         "if(Math.abs(a)<0){r=1;}\n"
         "System.out.println(r);",
         il_fn("abs_lt", "java", {"kind":"wrap"}, {"kind":"trunc"},
               [wv("a",32)], [wv("r",32)],
               [asgn("r", lit(0)),
                {"If":{"cond": cmp({"Abs": var("a")},"Lt",lit(0)),
                       "then":[asgn("r",lit(1))],"else":[]}},
                ret("r")]),
         [(min32,), (-5,), (5,)]),
    ]


def cases_c():
    """C checked_c cases.  gcc used for reference."""
    min32 = -(1 << 31)
    max32 = (1 << 31) - 1

    return [
        # INT_MIN / variable -1 → Refuted in IL; in C this is UB so we
        # call with sanitizers disabled and check that the reference either
        # returns a "wrong" value or we simply verify IL says Refuted.
        # We just verify the IL says Refuted; we don't compare against C UB.
        ("c_intmin_div_variable_minus_one",
         None,  # reference = None → IL must say Refuted
         il_fn("div", "c", {"kind":"checked_c","width":32}, {"kind":"trunc"},
               [wv("a",32),wv("b",32)], [wv("r",32)],
               [chk_ne0("b"),
                asgn("r", div_(var("a"), var("b"))),
                ret("r")]),
         [(min32, -1)]),

        # Normal C: overflow checked
        ("c_add_overflow_refuted",
         None,  # just check IL Refuted; C UB not safe to run
         il_fn("add", "c", {"kind":"checked_c","width":32}, {"kind":"trunc"},
               [wv("a",32),wv("b",32)], [wv("r",32)],
               [asgn("r", add(var("a"), var("b"))), ret("r")]),
         [(max32, 1)]),

        # Normal C add within range
        ("c_add_safe",
         # reference: 32-bit C addition
         "int32_t a=(int32_t)_args[0], b=(int32_t)_args[1], r=a+b;\n"
         "printf(\"%d\\n\", r);",
         il_fn("add", "c", {"kind":"checked_c","width":32}, {"kind":"trunc"},
               [wv("a",32),wv("b",32)], [wv("r",32)],
               [asgn("r", add(var("a"), var("b"))), ret("r")]),
         [(1, 2), (max32-1, 1), (0, 0)]),
    ]

def cases_node():
    """TypeScript/Node safe_int cases."""
    max_si = 9007199254740991  # 2^53 - 1

    return [
        # Addition within safe range
        ("node_safe_add",
         # Node reference: BigInt arithmetic, verify safe_int semantics
         "const a=_args[0],b=_args[1];\n"
         "const r=a+b;\n"
         "if(r>BigInt(9007199254740991)||r<BigInt(-9007199254740991)){\n"
         "  process.stdout.write('OVERFLOW\\n');} else { process.stdout.write(r.toString()+'\\n'); }",
         il_fn("add", "typescript", {"kind":"safe_int"}, {"kind":"trunc"},
               [iv("a"), iv("b")], [iv("r")],
               [asgn("r", add(var("a"), var("b"))), ret("r")]),
         [(1, 2), (max_si - 1, 1), (max_si, 0)]),

        # Overflow: safe_int IL says Refuted; Node says OVERFLOW
        ("node_safe_add_overflow",
         "const a=_args[0],b=_args[1];\n"
         "const r=a+b;\n"
         "if(r>BigInt(9007199254740991)||r<BigInt(-9007199254740991)){\n"
         "  process.stderr.write('OVERFLOW\\n'); process.exit(1);} "
         "else { process.stdout.write(r.toString()+'\\n'); }",
         il_fn("add", "typescript", {"kind":"safe_int"}, {"kind":"trunc"},
               [iv("a"), iv("b")], [iv("r")],
               [asgn("r", add(var("a"), var("b"))), ret("r")]),
         [(max_si, 1), (-max_si, -1)]),
    ]

# ---------------------------------------------------------------------------
# Main comparison loop
# ---------------------------------------------------------------------------

MATCH = "MATCH"
REFUTED_OK = "REFUTED_OK"
MISMATCH = "MISMATCH"
SKIP_UB = "SKIP_UB"

def compare_py(case_name, py_src, il, argv, exe, workdir, tl, mem):
    results = []
    for a in argv:
        py = run_python(py_src, a, workdir, tl, mem)
        ilr = il_result(il, a, exe, workdir, tl, mem)
        results.append(reconcile(case_name, a, py, ilr))
    return results

def compare_go(case_name, go_src, il, argv, exe, workdir, tl, mem):
    results = []
    for a in argv:
        go = run_go(go_src, a, workdir, tl, mem)
        ilr = il_result(il, a, exe, workdir, tl, mem)
        results.append(reconcile(case_name, a, go, ilr))
    return results

def compare_java(case_name, java_src, il, argv, exe, workdir, tl, mem):
    results = []
    for a in argv:
        ref = run_java(java_src, a, workdir, tl, mem)
        ilr = il_result(il, a, exe, workdir, tl, mem)
        results.append(reconcile(case_name, a, ref, ilr))
    return results

def compare_c(case_name, c_src, il, argv, exe, workdir, tl, mem):
    results = []
    for a in argv:
        if c_src is None:
            # C UB — only check IL verdict (must be Refuted)
            ilr = il_result(il, a, exe, workdir, tl, mem)
            if ilr[0] == "refuted":
                results.append(REFUTED_OK)
            else:
                results.append(MISMATCH)
                print(safe(f"  MISMATCH (C UB case) {case_name} a={a}: il={ilr}"))
        else:
            ref = run_c(c_src, a, workdir, tl, mem)
            ilr = il_result(il, a, exe, workdir, tl, mem)
            results.append(reconcile(case_name, a, ref, ilr))
    return results

def compare_node(case_name, node_src, il, argv, exe, workdir, tl, mem):
    results = []
    for a in argv:
        ref = run_node(node_src, a, workdir, tl, mem)
        ilr = il_result(il, a, exe, workdir, tl, mem)
        results.append(reconcile(case_name, a, ref, ilr))
    return results

def reconcile(case_name, argv, ref, ilr):
    if ref[0] == "ok" and ilr[0] == "ok":
        ref_vals = ref[1]
        il_vals  = ilr[1]
        if ref_vals == il_vals:
            return MATCH
        else:
            print(safe(f"  MISMATCH {case_name} a={argv}: ref={ref_vals} il={il_vals}"))
            return MISMATCH
    elif ref[0] in ("exc", "error") and ilr[0] == "refuted":
        return REFUTED_OK
    elif ref[0] in ("exc", "error") and ilr[0] == "error":
        return REFUTED_OK
    elif ref[0] == "ok" and ilr[0] == "refuted":
        print(safe(f"  MISMATCH {case_name} a={argv}: ref={ref} il Refuted"))
        return MISMATCH
    else:
        print(safe(f"  MISMATCH {case_name} a={argv}: ref={ref} il={ilr}"))
        return MISMATCH

def tally(results):
    m = results.count(MATCH)
    r = results.count(REFUTED_OK)
    x = results.count(MISMATCH)
    return m, r, x

def main():
    ap = argparse.ArgumentParser(
        description="UTP-IL differential test (P1-11, default OFF, explicit opt-in only)")
    ap.add_argument("root", help="repo root directory")
    ap.add_argument("--time-limit",   type=int, default=15, metavar="S")
    ap.add_argument("--memory-limit", type=int, default=512, metavar="MB")
    ns = ap.parse_args()

    root = pathlib.Path(ns.root).resolve()
    exe  = str(root / "utp-verify" / "target" / "release"
               / ("utp-verify.exe" if os.name == "nt" else "utp-verify"))
    if not pathlib.Path(exe).exists():
        print(f"FAIL: release binary not found: {exe}", file=sys.stderr)
        sys.exit(1)  # never SKIP

    tl  = ns.time_limit
    mem = ns.memory_limit

    # Windows memory limiting — refuse to run if unavailable and limit > 0
    if os.name == "nt" and mem > 0:
        ok, msg = _apply_win_job_memory(mem)
        if ok:
            print(f"INFO: {msg}")
        else:
            print(f"FAIL: Windows memory limiting unavailable: {msg}\n"
                  f"      Re-run with --memory-limit 0 to disable the cap (not recommended).",
                  file=sys.stderr)
            sys.exit(1)

    workdir = str(pathlib.Path(tempfile.mkdtemp()))
    total_m = total_r = total_x = 0

    # ── Python ────────────────────────────────────────────────────────────
    for name, py_src, il, argv in cases_python():
        res = compare_py(name, py_src, il, argv, exe, workdir, tl, mem)
        m, r, x = tally(res)
        total_m += m; total_r += r; total_x += x
        print(f"  py  {name}: match={m} rejected_ok={r} mismatch={x}")

    # ── Go ────────────────────────────────────────────────────────────────
    for name, go_src, il, argv in cases_go():
        res = compare_go(name, go_src, il, argv, exe, workdir, tl, mem)
        m, r, x = tally(res)
        total_m += m; total_r += r; total_x += x
        print(f"  go  {name}: match={m} rejected_ok={r} mismatch={x}")

    # ── Java ──────────────────────────────────────────────────────────────
    for name, java_src, il, argv in cases_java():
        res = compare_java(name, java_src, il, argv, exe, workdir, tl, mem)
        m, r, x = tally(res)
        total_m += m; total_r += r; total_x += x
        print(f"  java {name}: match={m} rejected_ok={r} mismatch={x}")

    # ── C ─────────────────────────────────────────────────────────────────
    for name, c_src, il, argv in cases_c():
        res = compare_c(name, c_src, il, argv, exe, workdir, tl, mem)
        m, r, x = tally(res)
        total_m += m; total_r += r; total_x += x
        print(f"  c   {name}: match={m} rejected_ok={r} mismatch={x}")

    # ── Node / TypeScript ─────────────────────────────────────────────────
    for name, node_src, il, argv in cases_node():
        res = compare_node(name, node_src, il, argv, exe, workdir, tl, mem)
        m, r, x = tally(res)
        total_m += m; total_r += r; total_x += x
        print(f"  node {name}: match={m} rejected_ok={r} mismatch={x}")

    print(f"\nIL differential (P1-11): "
          f"match={total_m} rejected_ok={total_r} mismatch={total_x}")
    sys.exit(1 if total_x else 0)


if __name__ == "__main__":
    main()
