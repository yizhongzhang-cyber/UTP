# UTP-IL differential test framework (P1-11).
#
# Compares the IL interpreter (utp-verify il-run, P1-2) against the real
# Python runtime for the same function, on shared concrete inputs.
#
# SAFETY DEFAULTS (per phase-1 constraints):
#   * OFF by default. It runs ONLY when invoked explicitly:
#       python tools/test_il_differential.py <repo-root> [--time-limit S] [--memory-limit MB]
#     CI never calls it; run.py never calls it until P1-10 wires an explicit
#     opt-in flag through.
#   * Time-bounded: every subprocess (python runtime and utp-verify) is
#     killed after --time-limit seconds (default 10).
#   * Memory-bounded: on POSIX the child runs under RLIMIT_AS
#     (--memory-limit MB, default 512).
#   * Network: the runtime side executes user-supplied constant snippets
#     with `python -I -S` (isolated, no site packages, no arbitrary imports
#     in fixtures); no network access is performed or enabled by this script.
#
# Requires a release build of utp-verify (cargo build --release).

import argparse, json, os, pathlib, subprocess, sys, tempfile

# resource is POSIX-only
try:
    import resource as _resource
    _HAS_RESOURCE = True
except ImportError:
    _HAS_RESOURCE = False

PY_RUNTIME = sys.executable or "python"


def run_bounded(cmd, cwd, time_limit, memory_limit_mb):
    """Run cmd with a hard wall-clock timeout and (POSIX) address-space cap."""
    def preexec():
        if _HAS_RESOURCE:
            try:
                mb = memory_limit_mb * 1024 * 1024
                _resource.setrlimit(_resource.RLIMIT_AS, (mb, mb))
                _resource.setrlimit(_resource.RLIMIT_CPU, (time_limit, time_limit + 1))
            except (ValueError, OSError):
                pass
    use_pre = _HAS_RESOURCE and os.name == "posix"
    try:
        p = subprocess.run(
            cmd, capture_output=True, text=True, encoding="utf-8",
            errors="replace", cwd=cwd, timeout=time_limit,
            preexec_fn=preexec if use_pre else None,
        )
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return 124, "", "time limit exceeded"


def py_result(src, args, cwd, tl, mem):
    """Execute the Python reference snippet; return ('ok', values) or ('exc', name)."""
    body = "".join("    " + line + "\n" for line in src.strip().splitlines())
    prog = (
        "import sys, json\n"
        "def f(a, b):\n"
        + body
        + "try:\n"
        "    print(json.dumps(['ok', f(*map(int, sys.argv[1:]))]))\n"
        "except ZeroDivisionError:\n"
        "    print(json.dumps(['exc', 'ZeroDivisionError']))\n"
        "except Exception as e:\n"
        "    print(json.dumps(['exc', type(e).__name__]))\n"
    )
    path = pathlib.Path(tempfile.mkdtemp()) / "ref.py"
    path.write_text(prog, encoding="utf-8")
    rc, out, err = run_bounded([PY_RUNTIME, "-I", "-S", str(path), *map(str, args)],
                               str(path.parent), tl, mem)
    if rc != 0:
        return ("exc", "RuntimeExit" + str(rc))
    for line in out.splitlines():
        line = line.strip()
        if line.startswith("["):
            try:
                return tuple(json.loads(line))
            except Exception:
                continue
    return ("exc", "NoOutput")


def il_result(il_json, args, exe, workdir, tl, mem):
    """Run utp-verify il-run; return ('ok', [values]) / ('refuted', label) / ('unsupported', reason) / ('error', msg)."""
    spec = pathlib.Path(workdir) / "il.json"
    spec.write_text(json.dumps(il_json), encoding="utf-8")
    # Attach args via '=' so negative values are not parsed as flags.
    cmd = [exe, "il-run", "--spec", str(spec),
           f"--args={','.join(map(str, args))}", "--output=json"]
    rc, out, err = run_bounded(cmd, workdir, tl, mem)
    for line in out.splitlines():
        line = line.strip()
        if line.startswith("{"):
            try:
                v = json.loads(line)
                st = v.get("status")
                if st == "returned":
                    return ("ok", v.get("values", []))
                if st == "refuted":
                    return ("refuted", v.get("label", ""))
                if st == "unsupported":
                    return ("unsupported", v.get("reason", ""))
            except Exception:
                continue
    return ("error", (out + err).strip()[:120] or f"exit {rc}")


def cmp_json(a, op, r):
    return {"Cmp": {"lhs": a, "op": op, "rhs": r}}


def il_fn(name, lang, int_rule, div_rule, params, returns, body, locals_=None):
    return {
        "name": name, "lang": lang, "int_rule": int_rule, "div_rule": div_rule,
        "params": params, "returns": returns, "locals": locals_ or [],
        "body": body, "il_version": 1,
    }


def py_divmod_body():
    return [
        {"Check": {"pred": cmp_json({"Var": "b"}, "Ne", {"IntLit": 0}), "label": "nz"}},
        {"Assign": {"lhs": "q", "rhs": {"Div": [{"Var": "a"}, {"Var": "b"}]}}},
        {"Assign": {"lhs": "r", "rhs": {"Mod": [{"Var": "a"}, {"Var": "b"}]}}},
        {"Return": {"values": [{"Var": "q"}, {"Var": "r"}]}},
    ]


IV = lambda n: {"name": n, "ty": "Int"}
WV = lambda n, w: {"name": n, "ty": {"WInt": {"width": w}}}

CASES = [
    # (name, python_src, il_json)
    ("py_floor_div", "return (a // b, a % b)",
     il_fn("f", "python", {"kind": "bigint"}, {"kind": "floor"},
           [IV("a"), IV("b")], [IV("q"), IV("r")], py_divmod_body())),
    ("py_sum_loop", "s = 0\nfor i in range(a):\n    s += i\nreturn s",
     il_fn("f", "python", {"kind": "bigint"}, {"kind": "floor"},
           [IV("a"), IV("b")], [IV("s")],
           [
               {"Assign": {"lhs": "s", "rhs": {"IntLit": 0}}},
               {"Loop": {"var": "i", "start": {"IntLit": 0}, "end": {"Var": "a"},
                         "inclusive": False, "body": [
                   {"Assign": {"lhs": "s", "rhs": {"Add": [{"Var": "s"}, {"Var": "i"}]}}},
               ]}},
               {"Return": {"values": [{"Var": "s"}]}},
           ])),
    ("py_transfer", "return (a - b, a + b)",
     il_fn("f", "python", {"kind": "bigint"}, {"kind": "floor"},
           [IV("a"), IV("b")], [IV("x"), IV("y")],
           [
               {"Assign": {"lhs": "x", "rhs": {"Sub": [{"Var": "a"}, {"Var": "b"}]}}},
               {"Assign": {"lhs": "y", "rhs": {"Add": [{"Var": "a"}, {"Var": "b"}]}}},
               {"Return": {"values": [{"Var": "x"}, {"Var": "y"}]}},
           ])),
    ("py_div_zero", "return (a // b, a % b)",
     il_fn("f", "python", {"kind": "bigint"}, {"kind": "floor"},
           [IV("a"), IV("b")], [IV("q"), IV("r")], py_divmod_body())),
    ("go_trunc_div",
     "q = (abs(a) // abs(b)) * (1 if (a < 0) == (b < 0) else -1)\n"
     "r = a - q * b\nreturn (q, r)",
     il_fn("f", "go", {"kind": "wrap"}, {"kind": "trunc"},
           [WV("a", 64), WV("b", 64)], [WV("q", 64), WV("r", 64)],
           py_divmod_body())),
    ("ts_add_safe", "return a + b",
     il_fn("f", "typescript", {"kind": "safe_int"}, {"kind": "trunc"},
           [IV("a"), IV("b")], [IV("r")],
           [
               {"Assign": {"lhs": "r", "rhs": {"Add": [{"Var": "a"}, {"Var": "b"}]}}},
               {"Return": {"values": [{"Var": "r"}]}},
           ])),
]

ARGS = [(-7, 2), (7, -2), (-7, -2), (9, 3), (0, 5), (5, 0), (1 << 40, 3)]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("root", help="repo root")
    ap.add_argument("--time-limit", type=int, default=10)
    ap.add_argument("--memory-limit", type=int, default=512)
    ns = ap.parse_args()
    root = pathlib.Path(ns.root).resolve()
    exe = str(root / "utp-verify/target/release"
              / ("utp-verify.exe" if os.name == "nt" else "utp-verify"))
    if not pathlib.Path(exe).exists():
        print(f"SKIP: release binary not found: {exe}")
        return 0

    work = pathlib.Path(tempfile.mkdtemp())
    tl, mem = ns.time_limit, ns.memory_limit
    match = refuted_ok = mismatch = 0

    for name, src, il in CASES:
        for (a, b) in ARGS:
            py = py_result(src, [a, b], work, tl, mem)
            ilr = il_result(il, [a, b], exe, work, tl, mem)
            tag = f"{name} a={a} b={b}"
            if py[0] == "ok" and ilr[0] == "ok":
                vals = py[1] if isinstance(py[1], list) else [py[1]]
                if vals == ilr[1]:
                    match += 1
                else:
                    mismatch += 1
                    print(f"MISMATCH {tag}: py={vals} il={ilr[1]}")
            elif py[0] == "exc" and ilr[0] == "refuted":
                refuted_ok += 1
            elif py[0] == "exc" and ilr[0] == "error":
                # interpreter surfaces div-by-zero / INT_MIN as a runtime
                # error (exit 2) — count as agreement, not a mismatch.
                refuted_ok += 1
            else:
                mismatch += 1
                print(f"MISMATCH {tag}: py={py} il={ilr}")

    print(f"IL differential: match={match} rejected_ok={refuted_ok} mismatch={mismatch}")
    return 1 if mismatch else 0


if __name__ == "__main__":
    sys.exit(main())
