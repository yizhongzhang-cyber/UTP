"""
tools/test_e2e.py — end-to-end regression tests for audit-2 items A1–A4.

A1: 'var = expr' inside a bounded for-loop must preserve the pre-loop value
    when the loop executes zero iterations. Verified three ways:
      (a) the translated Design post contains Implies(count>0, var'=expr)
          AND Implies(count<=0, var'=pre),
      (b) utp-verify refine against the CORRECT conditional spec exits 0,
          while refine against the WRONG unconditional spec (var'=expr even
          at zero iterations) exits non-zero,
      (c) real Python / Node.js execution over a matrix of inputs
          (negative counts, zero iterations, negative payloads) matches the
          conditional semantics.
A2: Python '//' and '%' (and '//=' / '%=') translate ONLY when the divisor
    is a positive integer literal; everything else raises TranslationError.
A3: TypeScript '%' and '%=' always raise; Math.floor(a / b) translates only
    with a positive literal divisor.
A4: translator output uses the Abs shape {"Abs": <expr>} (never a list), so
    utp-verify parses the translated Design JSON without serde errors —
    asserted by running `check` on the translated design and requiring exit 0.

Run:  python tools/test_e2e.py
"""

import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE    = Path(__file__).resolve().parent
ROOT    = HERE.parent


def _default_z3() -> Path:
    env = os.environ.get("UTP_Z3")
    if env:
        return Path(env)
    if sys.platform == "win32":
        return ROOT / "tools" / "z3-5.5.0-x64-win" / "bin" / "z3.exe"
    return ROOT / "tools" / "z3-5.5.0-x64-glibc-2.43" / "bin" / "z3"


def _utp_binary() -> Path:
    suffix = ".exe" if sys.platform == "win32" else ""
    rel = ROOT / "utp-verify" / "target" / "release" / f"utp-verify{suffix}"
    dbg = ROOT / "utp-verify" / "target" / "debug"   / f"utp-verify{suffix}"
    return rel if rel.exists() else dbg


Z3_PATH = _default_z3()
VERIFY  = _utp_binary()

sys.path.insert(0, str(HERE))
from py_translate import translate_python_function, strip_meta as py_strip, \
    TranslationError as PyTranslationError
from ts_translate import translate_ts_function, strip_meta as ts_strip, \
    TranslationError as TsTranslationError

PASS = "PASS"
FAIL = "FAIL"
_results = []


def check(name: str, cond: bool, msg: str = ""):
    tag = PASS if cond else FAIL
    print(f"  {tag}  {name}" + (f" — {msg}" if msg else ""))
    _results.append(cond)


def run_verify(argv):
    env = os.environ.copy()
    if "UTP_Z3" not in env:
        env["UTP_Z3"] = str(Z3_PATH)
    env["PYTHONIOENCODING"] = "utf-8"
    env["PYTHONUTF8"] = "1"
    r = subprocess.run([str(VERIFY)] + argv, capture_output=True, text=True,
                       encoding="utf-8", errors="replace", env=env, cwd=str(ROOT))
    return r.returncode, (r.stdout or "") + (r.stderr or "")


def py_translate_src(src: str, func: str, spec=None) -> dict:
    with tempfile.NamedTemporaryFile("w", suffix=".py", delete=False,
                                     encoding="utf-8") as f:
        f.write(src); path = f.name
    try:
        return py_strip(translate_python_function(path, func, spec))
    finally:
        os.unlink(path)


def ts_translate_src(src: str, func: str, spec=None) -> dict:
    with tempfile.NamedTemporaryFile("w", suffix=".ts", delete=False,
                                     encoding="utf-8") as f:
        f.write(src); path = f.name
    try:
        return ts_strip(translate_ts_function(path, func, spec))
    finally:
        os.unlink(path)


def write_tmp_json(obj) -> str:
    f = tempfile.NamedTemporaryFile("w", suffix=".json", delete=False,
                                    encoding="utf-8")
    json.dump(obj, f)
    f.close()
    return f.name


# ─────────────────────────────────────────────────────────────────────────────
# Shared spec builders for A1 (both languages use the same shapes)
# ─────────────────────────────────────────────────────────────────────────────

A1_PARAMS    = [{"name": "n", "ty": "Int"}, {"name": "b", "ty": "Int"}]
A1_RETURNS   = [{"name": "result", "ty": "Int"}]
_GT0   = {"Cmp": {"lhs": {"Var": "n"}, "op": "Gt", "rhs": {"IntLit": 0}}}
_LE0   = {"Cmp": {"lhs": {"Var": "n"}, "op": "Le", "rhs": {"IntLit": 0}}}
_RES_B = {"Cmp": {"lhs": {"PrimedVar": "result"}, "op": "Eq", "rhs": {"Var": "b"}}}
_RES_0 = {"Cmp": {"lhs": {"PrimedVar": "result"}, "op": "Eq", "rhs": {"IntLit": 0}}}

A1_SPEC_CORRECT = {
    "name": "loop_assign_spec",
    "params": A1_PARAMS,
    "returns": A1_RETURNS,
    "pre": "True",
    "post": {"And": [
        {"Implies": [_GT0, _RES_B]},
        {"Implies": [_LE0, _RES_0]},
    ]},
    "invariants": [],
}
A1_SPEC_WRONG = {
    "name": "loop_assign_spec_wrong",
    "params": A1_PARAMS,
    "returns": A1_RETURNS,
    "pre": "True",
    "post": _RES_B,
    "invariants": [],
}

SPEC_FOR_NAMES = {"returns": [{"name": "result", "ty": "Int"}]}

PY_LOOP_SRC = (
    "def loop_assign(n: int, b: int) -> int:\n"
    "    s = 0\n"
    "    for i in range(n):\n"
    "        s = b\n"
    "    return s\n"
)
TS_LOOP_SRC = (
    "function loop_assign(n: number, b: number): number {\n"
    "    let s = 0;\n"
    "    for (let i = 0; i < n; i++) {\n"
    "        s = b;\n"
    "    }\n"
    "    return s;\n"
    "}\n"
)

MATRIX_N = (-2, 0, 1, 3)
MATRIX_B = (-5, 0, 7)


def expected_loop_assign(n: int, b: int) -> int:
    return b if n > 0 else 0


def real_python_matrix() -> list:
    ns = {}
    exec(PY_LOOP_SRC, ns)  # real CPython execution of the exact source
    f = ns["loop_assign"]
    return [(n, b, f(n, b)) for n in MATRIX_N for b in MATRIX_B]


def real_node_matrix() -> list:
    node = shutil.which("node")
    if node is None:
        return None
    js = (
        "function loop_assign(n, b) { let s = 0; "
        "for (let i = 0; i < n; i++) { s = b; } return s; }\n"
        "const pairs = [%s];\n"
        "for (const [n, b] of pairs) { console.log(n + ' ' + b + ' ' + loop_assign(n, b)); }\n"
    ) % (", ".join(f"[{n}, {b}]" for n in MATRIX_N for b in MATRIX_B),)
    r = subprocess.run([node, "-e", js], capture_output=True, text=True,
                       encoding="utf-8", errors="replace")
    if r.returncode != 0:
        return None
    out = []
    for line in (r.stdout or "").splitlines():
        parts = line.split()
        if len(parts) == 3:
            out.append((int(parts[0]), int(parts[1]), int(parts[2])))
    return out


def assert_post_conditional(tag: str, impl: dict):
    ps = json.dumps(impl["post"])
    check(f"{tag} post contains Implies", '"Implies"' in ps)
    check(f"{tag} post has zero-iteration branch", '"Le"' in ps)
    check(f"{tag} post has positive-count branch", '"Gt"' in ps)


def refine_both_directions(tag: str, impl: dict):
    impl_path = write_tmp_json(impl)
    spec_ok   = write_tmp_json(A1_SPEC_CORRECT)
    spec_bad  = write_tmp_json(A1_SPEC_WRONG)
    try:
        code_ok, out_ok = run_verify(
            ["refine", "--spec", spec_ok, "--imp", impl_path, "--no-cache"])
        check(f"{tag} refines CORRECT conditional spec (exit 0)",
              code_ok == 0, f"exit={code_ok} {out_ok[:160]}")
        code_bad, out_bad = run_verify(
            ["refine", "--spec", spec_bad, "--imp", impl_path, "--no-cache"])
        check(f"{tag} does NOT refine unconditional spec (exit != 0)",
              code_bad != 0, f"exit={code_bad}")
    finally:
        for p in (impl_path, spec_ok, spec_bad):
            os.unlink(p)


def check_design_parses(tag: str, impl: dict):
    # A4: the translated Design JSON must be accepted by the Rust IR parser —
    # the old {"Abs": [x]} shape made `check` die with a serde parse error.
    impl_path = write_tmp_json(impl)
    try:
        code, out = run_verify(["check", "--spec", impl_path, "--no-cache"])
        check(f"{tag} translated design parses & checks (exit 0)",
              code == 0, f"exit={code} {out[:160]}")
    finally:
        os.unlink(impl_path)


def assert_abs_shape(tag: str, impl: dict):
    ps = json.dumps(impl["post"])
    check(f"{tag} Abs shape is object not list", '"Abs": [' not in ps)
    check(f"{tag} clamp uses Abs", '"Abs": {' in ps)


def run_all():
    print("E2E A1-a/A4: Python loop-assign translation shape")
    py_impl = py_translate_src(PY_LOOP_SRC, "loop_assign", SPEC_FOR_NAMES)
    assert_post_conditional("A1 py", py_impl)
    assert_abs_shape("A4 py", py_impl)
    check_design_parses("A4 py", py_impl)

    print("\nE2E A1-b: Python refine correct vs wrong spec")
    refine_both_directions("A1 py", py_impl)

    print("\nE2E A1-c: real Python execution matrix (negative/0/zero-iteration)")
    py_real = real_python_matrix()
    for n, b, got in py_real:
        exp = expected_loop_assign(n, b)
        check(f"A1 py real f(n={n}, b={b}) == {exp}", got == exp, f"got={got}")
        if n <= 0:
            check(f"A1 py zero-iter n={n} keeps pre-loop s=0", got == 0, f"got={got}")

    print("\nE2E A1-a/A4: TypeScript loop-assign translation shape")
    ts_impl = ts_translate_src(TS_LOOP_SRC, "loop_assign", SPEC_FOR_NAMES)
    assert_post_conditional("A1 ts", ts_impl)
    assert_abs_shape("A4 ts", ts_impl)
    check_design_parses("A4 ts", ts_impl)

    print("\nE2E A1-b: TypeScript refine correct vs wrong spec")
    refine_both_directions("A1 ts", ts_impl)

    print("\nE2E A1-c: real Node.js execution matrix (negative/0/zero-iteration)")
    ts_real = real_node_matrix()
    if ts_real is None:
        print("  SKIP  node unavailable — TS real-execution matrix skipped")
    else:
        for n, b, got in ts_real:
            exp = expected_loop_assign(n, b)
            check(f"A1 ts real f(n={n}, b={b}) == {exp}", got == exp, f"got={got}")
            if n <= 0:
                check(f"A1 ts zero-iter n={n} keeps pre-loop s=0", got == 0, f"got={got}")

    print("\nE2E A2: Python // and % divisor guards")
    py_pos_cases = [
        ("def g(a: int) -> int:\n    return a // 2\n", "IntDiv"),
        ("def g(a: int) -> int:\n    return a % 3\n", "Mod"),
    ]
    for src, needle in py_pos_cases:
        impl = py_translate_src(src, "g")
        check(f"A2 py positive-literal divisor yields {needle}",
              needle in json.dumps(impl["post"]))
    py_bad_cases = [
        ("def g(a: int, b: int) -> int:\n    return a // b\n",      "//"),
        ("def g(a: int, b: int) -> int:\n    return a % b\n",      "%"),
        ("def g(a: int) -> int:\n    return a // -2\n",            "// neg lit"),
        ("def g(a: int) -> int:\n    return a % -3\n",             "% neg lit"),
        ("def g(a: int, b: int) -> int:\n    a //= b\n    return a\n", "//="),
        ("def g(a: int, b: int) -> int:\n    a %= b\n    return a\n",   "%="),
        ("def g(a: int, b: int, n: int) -> int:\n"
         "    t = 0\n"
         "    for i in range(n):\n"
         "        t += a // b\n"
         "    return t\n", "// in loop body"),
    ]
    for src, label in py_bad_cases:
        try:
            py_translate_src(src, "g")
            check(f"A2 py {label} raises TranslationError", False, "no raise")
        except PyTranslationError:
            check(f"A2 py {label} raises TranslationError", True)

    print("\nE2E A3: TypeScript % and Math.floor divisor guards")
    ts_pos = ("function g(a: number): number { return Math.floor(a / 4); }",)
    impl = ts_translate_src(ts_pos[0], "g")
    check("A3 ts Math.floor(a / 4) yields IntDiv",
          '"IntDiv"' in json.dumps(impl["post"]))
    ts_bad_cases = [
        ("function g(a: number, b: number): number { return a % b; }", "%"),
        ("function g(a: number, b: number): number { return a % 3; }",  "% pos lit"),
        ("function g(a: number, b: number): number { a %= b; return a; }", "%="),
        ("function g(a: number, b: number): number { return Math.floor(a / b); }",
         "floor var divisor"),
        ("function g(a: number): number { return Math.floor(a / -2); }",
         "floor neg divisor"),
    ]
    for src, label in ts_bad_cases:
        try:
            ts_translate_src(src, "g")
            check(f"A3 ts {label} raises TranslationError", False, "no raise")
        except TsTranslationError:
            check(f"A3 ts {label} raises TranslationError", True)

    total  = len(_results)
    passed = sum(_results)
    print("=" * 50)
    print(f"Results: {passed}/{total} passed")
    if passed < total:
        sys.exit(1)


if __name__ == "__main__":
    run_all()
