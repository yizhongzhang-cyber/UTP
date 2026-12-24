"""
Tests for tools/ts_translate.py
Run:  python tools/test_ts_translate.py
"""

import sys, os, tempfile, json
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from ts_translate import translate_ts_function, strip_meta, TranslationError

PASS = "\033[32mPASS\033[0m"
FAIL = "\033[31mFAIL\033[0m"
_results = []

BANKING = str(Path(__file__).parent.parent / "examples" / "banking.ts")


def check(name: str, cond: bool, msg: str = ""):
    tag = PASS if cond else FAIL
    print(f"  {tag}  {name}" + (f" — {msg}" if msg else ""))
    _results.append(cond)


def with_src(src: str, func: str, spec=None):
    with tempfile.NamedTemporaryFile("w", suffix=".ts", delete=False,
                                     encoding="utf-8") as f:
        f.write(src); name = f.name
    try:
        return translate_ts_function(name, func, spec)
    finally:
        os.unlink(name)


def clean(src, func, spec=None):
    return strip_meta(with_src(src, func, spec))


def run_all():

    # ── T1: transfer — straight-line, 2-tuple return ─────────────────────────
    print("T1: transfer from banking.ts — straight-line 2-tuple")
    impl = strip_meta(translate_ts_function(BANKING, "transfer"))
    check("T1 name",          impl["name"] == "transfer")
    check("T1 params count",  len(impl["params"]) == 3)
    check("T1 returns count", len(impl["returns"]) == 2)
    ps = json.dumps(impl["post"])
    check("T1 post PrimedVar", "PrimedVar" in ps)
    check("T1 post Sub",       "Sub" in ps)
    check("T1 post Add",       "Add" in ps)
    check("T1 no meta",        not any(k.startswith("_") for k in impl))

    # ── T2: applyDiscount — Math.floor + ternary-return ───────────────────────
    print("T2: applyDiscount — Math.floor, ternary in return")
    impl2 = strip_meta(translate_ts_function(BANKING, "applyDiscount"))
    ps2 = json.dumps(impl2["post"])
    check("T2 returns 1 var", len(impl2["returns"]) == 1)
    check("T2 post Implies",  "Implies" in ps2)
    check("T2 post Not",      "Not" in ps2)
    check("T2 post IntDiv",   "IntDiv" in ps2)

    # ── T3: buggy transfer differs from correct ───────────────────────────────
    print("T3: buggy vs correct transfer — posts must differ")
    ok  = translate_ts_function(BANKING, "transfer")
    bug = translate_ts_function(BANKING, "transferBuggy")
    check("T3 posts differ", json.dumps(ok["post"]) != json.dumps(bug["post"]))

    # ── T4: classify — else-if chain ──────────────────────────────────────────
    print("T4: classify — else-if chain, 3-branch post")
    impl4 = strip_meta(translate_ts_function(BANKING, "classify"))
    ps4 = json.dumps(impl4["post"])
    check("T4 returns 1 var",    len(impl4["returns"]) == 1)
    check("T4 post has And",     "And" in ps4)
    check("T4 three Implies",    ps4.count("Implies") == 3)
    check("T4 neg -1 present",   '"Neg"' in ps4)

    # ── T5: sumRange — for loop, acc += i ────────────────────────────────────
    print("T5: sumRange — for-loop closed form")
    impl5 = strip_meta(translate_ts_function(BANKING, "sumRange"))
    ps5 = json.dumps(impl5["post"])
    check("T5 1 return var",    len(impl5["returns"]) == 1)
    check("T5 post PrimedVar",  "PrimedVar" in ps5)
    check("T5 post IntDiv",     "IntDiv" in ps5)   # triangular number
    check("T5 post Mul",        "Mul" in ps5)

    # ── T6: dotProduct — acc += i*scale (k*i pattern) ────────────────────────
    print("T6: dotProduct — acc += i*scale")
    impl6 = strip_meta(translate_ts_function(BANKING, "dotProduct"))
    ps6 = json.dumps(impl6["post"])
    check("T6 1 return var",   len(impl6["returns"]) == 1)
    check("T6 post Mul",       "Mul" in ps6)
    check("T6 scale present",  '"Var": "scale"' in ps6)

    # ── T7: clampedDiscount — Math.min ───────────────────────────────────────
    print("T7: clampedDiscount — Math.min encoding")
    impl7 = strip_meta(translate_ts_function(BANKING, "clampedDiscount"))
    ps7 = json.dumps(impl7["post"])
    check("T7 1 return var",  len(impl7["returns"]) == 1)
    check("T7 post Abs",      "Abs" in ps7)      # arithmetic min uses Abs

    # ── T8: absVal — ternary return -x : x ───────────────────────────────────
    print("T8: absVal — ternary return")
    impl8 = strip_meta(translate_ts_function(BANKING, "absVal"))
    ps8 = json.dumps(impl8["post"])
    check("T8 Implies",  "Implies" in ps8)
    check("T8 Neg",      "Neg" in ps8)

    # ── T9: strip_meta removes _ keys ─────────────────────────────────────────
    print("T9: strip_meta removes metadata keys")
    raw = translate_ts_function(BANKING, "transfer")
    check("T9 raw has _translator", "_translator" in raw)
    check("T9 clean no _",          not any(k.startswith("_") for k in strip_meta(raw)))

    # ── T10: spec specifies return names ──────────────────────────────────────
    print("T10: spec provides return names")
    spec = {"returns": [{"name": "fromBal", "ty": "Int"}, {"name": "toBal", "ty": "Int"}]}
    impl10 = strip_meta(translate_ts_function(BANKING, "transfer", spec=spec))
    names = [r["name"] for r in impl10["returns"]]
    check("T10 names from spec", names == ["fromBal", "toBal"])
    ps10 = json.dumps(impl10["post"])
    check("T10 post uses spec names", '"fromBal"' in ps10 and '"toBal"' in ps10)

    # ── T11: param types extracted correctly ──────────────────────────────────
    print("T11: param type extraction")
    src11 = "export function f(a: number, b: boolean, c: string): number { return a; }"
    impl11 = clean(src11, "f")
    tys = [p["ty"] for p in impl11["params"]]
    check("T11 number→Int",   tys[0] == "Int")
    check("T11 boolean→Bool", tys[1] == "Bool")
    check("T11 string→Str",   tys[2] == "Str")

    # ── T12: return type annotation ───────────────────────────────────────────
    print("T12: return type annotation")
    src12 = "function f(x: number): boolean { return x > 0 ? true : false; }"
    impl12 = clean(src12, "f")
    check("T12 return ty Bool", impl12["returns"][0]["ty"] == "Bool")

    # ── T13: compound assignments ──────────────────────────────────────────────
    print("T13: compound assignments +=, -=, *=")
    src13 = """
function f(x: number, y: number): number {
  let r = x;
  r += y;
  r -= 1;
  r *= 2;
  return r;
}
"""
    impl13 = clean(src13, "f")
    ps13 = json.dumps(impl13["post"])
    check("T13 Add", "Add" in ps13)
    check("T13 Sub", "Sub" in ps13)
    check("T13 Mul", "Mul" in ps13)

    # ── T14: nested if/else ────────────────────────────────────────────────────
    print("T14: nested if/else")
    src14 = """
function f(a: number, b: number): number {
  if (a > b) {
    if (a > 0) { return a; } else { return b; }
  } else {
    return b;
  }
}
"""
    impl14 = clean(src14, "f")
    ps14 = json.dumps(impl14["post"])
    check("T14 has Implies",   "Implies" in ps14)
    check("T14 has Gt",        '"Gt"' in ps14)

    # ── T15: for loop with explicit start (i = 2) ─────────────────────────────
    print("T15: for loop with start=2 (acc += c pattern)")
    src15 = """
function f(n: number): number {
  let total = 0;
  for (let i = 2; i < n; i++) {
    total += 3;
  }
  return total;
}
"""
    impl15 = clean(src15, "f")
    ps15 = json.dumps(impl15["post"])
    check("T15 Mul present",  "Mul" in ps15)
    check("T15 IntLit 3",     '"IntLit": 3' in ps15)

    # ── T16: for loop with inclusive bound (i <= n) ───────────────────────────
    print("T16: for loop with i <= n (inclusive)")
    src16 = """
function f(n: number): number {
  let s = 0;
  for (let i = 1; i <= n; i++) {
    s += 1;
  }
  return s;
}
"""
    impl16 = clean(src16, "f")
    ps16 = json.dumps(impl16["post"])
    check("T16 Add 1 to count", "Add" in ps16)

    # ── T17: Math.abs ─────────────────────────────────────────────────────────
    print("T17: Math.abs")
    src17 = "function f(x: number): number { return Math.abs(x); }"
    impl17 = clean(src17, "f")
    ps17 = json.dumps(impl17["post"])
    check("T17 Abs",  "Abs" in ps17)
    check("T17 Var x", '"Var": "x"' in ps17)

    # ── T18: Math.max ─────────────────────────────────────────────────────────
    print("T18: Math.max")
    src18 = "function f(a: number, b: number): number { return Math.max(a, b); }"
    impl18 = clean(src18, "f")
    ps18 = json.dumps(impl18["post"])
    check("T18 Abs in max", "Abs" in ps18)
    check("T18 Add",        "Add" in ps18)

    # ── T19: boolean literal in expression ────────────────────────────────────
    print("T19: boolean literal")
    src19 = "function f(x: number): boolean { return x > 0 ? true : false; }"
    impl19 = clean(src19, "f")
    ps19 = json.dumps(impl19["post"])
    check("T19 BoolLit true",  '"BoolLit": true' in ps19)
    check("T19 BoolLit false", '"BoolLit": false' in ps19)

    # ── T20: while → TranslationError ─────────────────────────────────────────
    print("T20: while loop → TranslationError")
    src20 = """
function f(n: number): number {
  let i = 0;
  while (i < n) { i += 1; }
  return i;
}
"""
    try:
        with_src(src20, "f"); check("T20 raises", False, "should have raised")
    except TranslationError as e:
        check("T20 raises", True, str(e)[:60])

    # ── T21: class → TranslationError ─────────────────────────────────────────
    print("T21: class → TranslationError")
    src21 = """
function f(x: number): number {
  class Foo {}
  return x;
}
"""
    try:
        with_src(src21, "f"); check("T21 raises", False, "should have raised")
    except TranslationError as e:
        check("T21 raises", True, str(e)[:60])

    # ── T22: attribute access (non-Math) → TranslationError ───────────────────
    print("T22: non-Math attribute access → TranslationError")
    src22 = "function f(arr: number): number { return arr.length; }"
    try:
        with_src(src22, "f"); check("T22 raises", False, "should have raised")
    except TranslationError as e:
        check("T22 raises", True, str(e)[:60])

    # ── T23: free function call → TranslationError ────────────────────────────
    print("T23: free function call → TranslationError")
    src23 = "function f(x: number): number { return foo(x); }"
    try:
        with_src(src23, "f"); check("T23 raises", False, "should have raised")
    except TranslationError as e:
        check("T23 raises", True, str(e)[:60])

    # ── T24: ternary in assignment position → TranslationError ────────────────
    print("T24: ternary in assignment context → TranslationError")
    src24 = """
function f(x: number): number {
  const r = x > 0 ? x : 0;
  return r;
}
"""
    try:
        with_src(src24, "f"); check("T24 raises", False, "should have raised")
    except TranslationError as e:
        check("T24 raises", True, str(e)[:60])

    # ── T25: function not found → TranslationError ────────────────────────────
    print("T25: missing function → TranslationError")
    try:
        translate_ts_function(BANKING, "nonExistent")
        check("T25 raises", False, "should have raised")
    except TranslationError as e:
        check("T25 raises", True, str(e)[:60])

    # ── T26: export keyword is transparent ────────────────────────────────────
    print("T26: export keyword transparent")
    src26 = "export function add(a: number, b: number): number { return a + b; }"
    impl26 = clean(src26, "add")
    check("T26 name",   impl26["name"] == "add")
    check("T26 params", len(impl26["params"]) == 2)

    # ── T27: single-path post is not wrapped in And ───────────────────────────
    print("T27: single-path post is a single Cmp, not And")
    src27 = "function f(x: number): number { return x + 1; }"
    impl27 = clean(src27, "f")
    check("T27 top-level Cmp", "Cmp" in impl27["post"])
    check("T27 no And wrapper", "And" not in impl27["post"])

    # ── T28: pre is always True ───────────────────────────────────────────────
    print("T28: pre is 'True'")
    check("T28 pre=True", strip_meta(translate_ts_function(BANKING, "transfer"))["pre"] == "True")

    # ── T29: invariants list is empty ─────────────────────────────────────────
    print("T29: invariants list is empty")
    check("T29 invariants []", strip_meta(translate_ts_function(BANKING, "sumRange"))["invariants"] == [])

    # ── T30: for loop updates symtab, rest of function sees closed form ────────
    print("T30: for-loop result used after loop")
    src30 = """
function f(n: number): number {
  let s = 0;
  for (let i = 0; i < n; i++) {
    s += 1;
  }
  const r = s + 1;
  return r;
}
"""
    impl30 = clean(src30, "f")
    ps30 = json.dumps(impl30["post"])
    check("T30 Add for s+1", ps30.count('"Add"') >= 1)
    check("T30 PrimedVar",   "PrimedVar" in ps30)

    # ── summary ───────────────────────────────────────────────────────────────
    total  = len(_results)
    passed = sum(_results)
    print(f"\n{'='*50}")
    print(f"Results: {passed}/{total} passed")
    if passed < total:
        sys.exit(1)


def run_new_defect_tests():
    """D5-D10 regression tests — added before fixes, expected to FAIL initially."""

    def with_src(src: str, func: str, spec=None):
        with tempfile.NamedTemporaryFile("w", suffix=".ts", delete=False,
                                         encoding="utf-8") as f:
            f.write(src); name = f.name
        try:
            return translate_ts_function(name, func, spec)
        finally:
            os.unlink(name)

    def clean(src, func, spec=None):
        return strip_meta(with_src(src, func, spec))

    # ── D5-TS: two increments per iteration ─────────────────────────────
    print("\nD5-TS: loop body increments twice — both must count")
    srcD5 = "function twice(n: number): number { let s = 0; for (let i = 0; i < n; i++) { s += 1; s += 1; } return s; }"
    srcD5o = "function once(n: number): number { let s = 0; for (let i = 0; i < n; i++) { s += 1; } return s; }"
    p2 = json.dumps(clean(srcD5, "twice")["post"])
    p1 = json.dumps(clean(srcD5o, "once")["post"])
    check("D5-TS posts differ", p2 != p1)
    check("D5-TS extra Mul",    p2.count('"Mul"') == p1.count('"Mul"') + 1,
          f"once={p1.count(chr(34)+'Mul'+chr(34))} twice={p2.count(chr(34)+'Mul'+chr(34))}")

    # ── D6-TS: cross-variable accumulation ──────────────────────────────
    print("D6-TS: s += 1; t += s — t must see s's per-iteration growth")
    srcD6 = "function two(n: number): number { let s = 0; let t = 0; for (let i = 0; i < n; i++) { s += 1; t += s; } return t; }"
    p6 = json.dumps(clean(srcD6, "two")["post"])
    check("D6-TS IntDiv present",   '"IntDiv"' in p6, "Σk term needs IntDiv")
    check("D6-TS multiple Mul",     p6.count('"Mul"') >= 2)

    # ── D7-TS: count clamped for n<0 ───────────────────────────────────
    print("D7-TS: for(i=0;i<n;i++) count must clamp to max(0,n)")
    srcD7 = "function loop(n: number, c: number): number { let s = 0; for (let i = 0; i < n; i++) { s += c; } return s; }"
    srcD7inc = "function loopi(n: number, c: number): number { let s = 0; for (let i = 0; i <= n; i++) { s += c; } return s; }"
    p7  = json.dumps(clean(srcD7,   "loop")["post"])
    p7i = json.dumps(clean(srcD7inc,"loopi")["post"])
    check("D7-TS lt  Abs clamp",  '"Abs"' in p7,  "max(0,n) needs Abs")
    check("D7-TS lte Abs clamp",  '"Abs"' in p7i, "max(0,n+1) needs Abs")

    # ── D8-TS: fall-through branch rejected ─────────────────────────────
    print("D8-TS: branch without return raises")
    srcD8 = "function noret(x: number): number { if (x > 0) { return 1; } }"
    try:
        with_src(srcD8, "noret")
        check("D8-TS fallthrough raises", False, "should have raised")
    except TranslationError as e:
        check("D8-TS fallthrough raises", True, str(e)[:60])
    srcD8c = "function both(x: number): number { if (x > 0) { return 1; } else { return 0; } }"
    check("D8-TS proper branch ok", clean(srcD8c, "both")["returns"][0]["ty"] == "Int")

    # ── D9: float literal must raise ────────────────────────────────────
    print("D9: float literals must raise TranslationError")
    for src_f, label in [
        ("function f(x: number): number { return x + 2.5; }", "2.5 raises"),
        ("function f(x: number): number { return 2.5; }",     "bare 2.5 raises"),
        ("function f(x: number): number { return 1e3; }",     "1e3 raises"),
    ]:
        try:
            with_src(src_f, "f")
            check(f"D9 {label}", False, "should have raised")
        except TranslationError as e:
            check(f"D9 {label}", True, str(e)[:60])
    # integer literal must NOT raise
    impl_int = clean("function f(x: number): number { return x + 2; }", "f")
    check("D9 integer ok", '"IntLit": 2' in json.dumps(impl_int["post"]))

    # ── D10: division outside Math.floor must raise ──────────────────────
    print("D10: bare division must raise; floor(a/b) must yield IntDiv")
    for src_d, label in [
        ("function f(x: number): number { return x / 2; }",          "x/2 raises"),
        ("function f(a: number, b: number): number { return Math.min(a / 2, b); }", "min(a/2,b) raises"),
    ]:
        try:
            with_src(src_d, "f")
            check(f"D10 {label}", False, "should have raised")
        except TranslationError as e:
            check(f"D10 {label}", True, str(e)[:60])
    # /= must raise
    try:
        with_src("function f(x: number): number { x /= 2; return x; }", "f")
        check("D10 /= raises", False, "should have raised")
    except TranslationError as e:
        check("D10 /= raises", True, str(e)[:60])
    # %/%= must raise (B3)
    try:
        with_src("function f(x: number): number { x %= 3; return x; }", "f")
        check("D10/%=  raises (B3)", False, "should have raised")
    except TranslationError as e:
        check("D10/%=  raises (B3)", True, str(e)[:60])
    # Math.floor(a / b) with positive literal divisor must work (B3)
    impl_floor = clean("function f(x: number): number { return Math.floor(x / 2); }", "f")
    p_floor = json.dumps(impl_floor["post"])
    check("D10 floor/div pos-lit → IntDiv", '"IntDiv"' in p_floor)
    # Math.floor(x / y) with variable y → UNSUPPORTED (B3: sign of y unknown)
    try:
        with_src("function f(x: number, y: number): number { return Math.floor(x / y); }", "f")
        check("D10 floor/div var-divisor raises (B3)", False, "should have raised")
    except TranslationError as e:
        check("D10 floor/div var-divisor raises (B3)", True, str(e)[:60])
    # banking.ts applyDiscount uses Math.floor(price * ... / 100) — divisor 100 is literal ✓
    impl_ad = strip_meta(translate_ts_function(BANKING, "applyDiscount"))
    check("D10 banking applyDiscount still works", '"IntDiv"' in json.dumps(impl_ad["post"]))


if __name__ == "__main__":
    run_all()
    run_new_defect_tests()


