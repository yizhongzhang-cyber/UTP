"""
Tests for tools/py_translate.py
Run:  python tools/test_py_translate.py
"""

import sys, os, tempfile, json
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from py_translate import translate_python_function, strip_meta, TranslationError

PASS = "\033[32mPASS\033[0m"
FAIL = "\033[31mFAIL\033[0m"

_results = []

def check(name: str, cond: bool, msg: str = ""):
    tag = PASS if cond else FAIL
    print(f"  {tag}  {name}" + (f" — {msg}" if msg else ""))
    _results.append(cond)

def run_all():
    # ── helpers ───────────────────────────────────────────────────────────────
    def with_src(src: str, func: str, spec=None):
        with tempfile.NamedTemporaryFile("w", suffix=".py", delete=False,
                                        encoding="utf-8") as f:
            f.write(src); name = f.name
        try:
            return translate_python_function(name, func, spec)
        finally:
            os.unlink(name)

    def with_src_clean(src, func, spec=None):
        return strip_meta(with_src(src, func, spec))

    # ── T1: banking.py::transfer — straight-line, 2-tuple return ─────────────
    print("T1: straight-line transfer, 2-tuple return")
    src = """
def transfer(from_balance: int, to_balance: int, amount: int):
    new_from = from_balance - amount
    new_to = to_balance + amount
    return new_from, new_to
"""
    impl = with_src_clean(src, "transfer")
    check("T1 name",    impl["name"] == "INTENTIONAL_BREAK_FOR_CI_RED_PROOF")
    check("T1 params",  len(impl["params"]) == 3)
    check("T1 returns", len(impl["returns"]) == 2)
    post = impl["post"]
    post_str = json.dumps(post)
    check("T1 post has PrimedVar", "PrimedVar" in post_str)
    check("T1 post has Sub",       "Sub" in post_str)
    check("T1 post has Add",       "Add" in post_str)
    check("T1 no meta keys",       not any(k.startswith("_") for k in impl))

    # ── T2: apply_discount — if/else branch, 2-path post ─────────────────────
    print("T2: if/else apply_discount")
    src2 = """
def apply_discount(price: int, is_member: bool) -> int:
    if is_member:
        result = price - 10
    else:
        result = price
    return result
"""
    impl2 = with_src_clean(src2, "apply_discount")
    post2 = impl2["post"]
    post2_str = json.dumps(post2)
    # post should have two Implies branches (And of two Implies)
    check("T2 returns 1 var",   len(impl2["returns"]) == 1)
    check("T2 post has Implies", "Implies" in post2_str)
    check("T2 post has Not",     "Not" in post2_str)

    # ── T3: buggy version — post differs from correct ─────────────────────────
    print("T3: buggy transfer — post differs from correct")
    src_buggy = """
def transfer_buggy(from_balance: int, to_balance: int, amount: int):
    new_from = from_balance - amount
    new_to = to_balance - amount   # bug: should be +
    return new_from, new_to
"""
    impl_ok   = with_src(src, "transfer")
    impl_bug  = with_src(src_buggy, "transfer_buggy")
    check("T3 posts differ", json.dumps(impl_ok["post"]) != json.dumps(impl_bug["post"]),
          "correct vs buggy")

    # ── T4: for loop → TranslationError ──────────────────────────────────────
    print("T4: for loop → TranslationError")
    src4 = """
def sum_list(items: list):
    total = 0
    for x in items:
        total += x
    return total
"""
    try:
        with_src(src4, "sum_list")
        check("T4 for raises", False, "should have raised TranslationError")
    except TranslationError as e:
        check("T4 for raises", True, str(e)[:60])

    # ── T5: unknown function call → TranslationError ──────────────────────
    print("T5: unknown function call → TranslationError")
    src5 = """
def wrap(x: int) -> int:
    return helper(x)
"""
    try:
        with_src(src5, "wrap")
        check("T5 call raises", False, "should have raised TranslationError")
    except TranslationError as e:
        check("T5 call raises", True, str(e)[:60])

    # ── T6: single int return → result name default ───────────────────────────
    print("T6: single return → result")
    src6 = """
def double(x: int) -> int:
    return x * 2
"""
    impl6 = with_src_clean(src6, "double")
    check("T6 single return name", impl6["returns"][0]["name"] == "result")
    check("T6 Mul in post", "Mul" in json.dumps(impl6["post"]))

    # ── T7: tuple return with spec → uses spec names ──────────────────────────
    print("T7: tuple return uses spec return names")
    src7 = """
def swap(a: int, b: int):
    return b, a
"""
    mock_spec = {"returns": [{"name": "out_a", "ty": "Int"},
                              {"name": "out_b", "ty": "Int"}]}
    impl7 = with_src_clean(src7, "swap", spec=mock_spec)
    names = [r["name"] for r in impl7["returns"]]
    check("T7 spec names used", names == ["out_a", "out_b"], str(names))
    post7 = json.dumps(impl7["post"])
    check("T7 PrimedVar out_a", "out_a" in post7)
    check("T7 PrimedVar out_b", "out_b" in post7)

    # ── T8: strip_meta removes _ keys ─────────────────────────────────────────
    print("T8: strip_meta")
    d = {"name": "f", "_translator": "x", "post": "True"}
    clean = strip_meta(d)
    check("T8 strips _translator", "_translator" not in clean)
    check("T8 keeps name",         "name" in clean)
    check("T8 keeps post",         "post" in clean)

    # ── T9: augmented assignment ───────────────────────────────────────────────
    print("T9: augmented assignment (+=)")
    src9 = """
def inc(x: int) -> int:
    x += 1
    return x
"""
    impl9 = with_src_clean(src9, "inc")
    post9 = json.dumps(impl9["post"])
    check("T9 Add in post", "Add" in post9)
    check("T9 IntLit 1",    "1" in post9)

    # ── T10: multi-level elif ─────────────────────────────────────────────────
    print("T10: multi-level elif (3-way branch)")
    src10 = """
def classify(score: int) -> int:
    if score >= 90:
        grade = 1
    elif score >= 60:
        grade = 2
    else:
        grade = 3
    return grade
"""
    impl10 = with_src_clean(src10, "classify")
    post10 = json.dumps(impl10["post"])
    check("T10 returns 1 var",    len(impl10["returns"]) == 1)
    check("T10 has Implies",      "Implies" in post10)
    # Three branches → at least two Implies in the And
    check("T10 at least 2 Implies", post10.count('"Implies"') >= 2)
    check("T10 grade=1 literal",  '"IntLit": 1' in post10 or '"IntLit":1' in post10)
    check("T10 grade=3 literal",  '"IntLit": 3' in post10 or '"IntLit":3' in post10)

    # ── T11: a // b with variable divisor → UNSUPPORTED (B2) ──────────────────
    print("T11: a // b with variable divisor → UNSUPPORTED (B2)")
    src11 = """
def safe_div(a: int, b: int) -> int:
    if b == 0:
        return 0
    result = a // b
    return result
"""
    try:
        with_src(src11, "safe_div")
        check("T11 var-divisor raises (B2)", False, "should have raised TranslationError")
    except TranslationError as e:
        check("T11 var-divisor raises (B2)", True, str(e)[:80])
    # Positive integer literal divisor must still work (the common case)
    src11b = """
def half(a: int) -> int:
    return a // 2
"""
    impl11b = with_src_clean(src11b, "half")
    post11b = json.dumps(impl11b["post"])
    check("T11b literal divisor OK",  "IntDiv" in post11b)
    check("T11b IntLit 2 in post",    '"IntLit": 2' in post11b or '"IntLit":2' in post11b)

    # ── T12: augmented-assignment chain (multiple +=/-=) ─────────────────────
    print("T12: augmented-assignment chain")
    src12 = """
def accumulate(x: int, y: int, z: int) -> int:
    total = x
    total += y
    total -= z
    return total
"""
    impl12 = with_src_clean(src12, "accumulate")
    post12 = json.dumps(impl12["post"])
    check("T12 Add in post",   "Add" in post12)
    check("T12 Sub in post",   "Sub" in post12)
    check("T12 single return", len(impl12["returns"]) == 1)

    # ── T13: boolean condition with and/or ────────────────────────────────────
    print("T13: boolean condition (and / or)")
    src13 = """
def in_range(x: int, lo: int, hi: int) -> bool:
    if x >= lo and x <= hi:
        ok = True
    else:
        ok = False
    return ok
"""
    impl13 = with_src_clean(src13, "in_range")
    post13 = json.dumps(impl13["post"])
    check("T13 Ge present",    "Ge" in post13)
    check("T13 Le present",    "Le" in post13)
    check("T13 And in cond",   "And" in post13)

    # ── T14: unary minus ──────────────────────────────────────────────────────
    print("T14: unary minus (negation)")
    src14 = """
def negate(x: int) -> int:
    result = -x
    return result
"""
    impl14 = with_src_clean(src14, "negate")
    post14 = json.dumps(impl14["post"])
    check("T14 Neg in post",   "Neg" in post14 or "Mul" in post14,
          "unary minus encoded as Neg or Mul(-1,...)")

    # ── T15: for range, constant body (sum of constant) ──────────────────
    print("T15: for i in range(n): total += step  →  total + n*step")
    src15 = """
def add_n_times(total: int, step: int, n: int) -> int:
    for i in range(n):
        total += step
    return total
"""
    impl15 = with_src_clean(src15, "add_n_times")
    post15 = json.dumps(impl15["post"])
    check("T15 Mul in post",  "Mul" in post15, "n*step must appear")
    check("T15 Add in post",  "Add" in post15)
    check("T15 no ForAll",    "ForAll" not in post15, "closed-form, no quantifier")

    # ── T16: for range, sum 0..n-1 (triangular number) ───────────────────
    print("T16: for i in range(n): total += i  →  total + n*(n-1)//2")
    src16 = """
def triangular(n: int) -> int:
    total = 0
    for i in range(n):
        total += i
    return total
"""
    impl16 = with_src_clean(src16, "triangular")
    post16 = json.dumps(impl16["post"])
    check("T16 IntDiv in post", "IntDiv" in post16, "n*(n-1)//2 needs IntDiv")
    check("T16 IntLit 2",       '"IntLit": 2' in post16 or '"IntLit":2' in post16)
    check("T16 IntLit 1",       '"IntLit": 1' in post16 or '"IntLit":1' in post16)

    # ── T17: for range, weighted sum (k * i) ─────────────────────────────
    print("T17: for i in range(n): acc += k * i  →  acc + k*n*(n-1)//2")
    src17 = """
def weighted_sum(k: int, n: int) -> int:
    acc = 0
    for i in range(n):
        acc += k * i
    return acc
"""
    impl17 = with_src_clean(src17, "weighted_sum")
    post17 = json.dumps(impl17["post"])
    check("T17 Mul present",   "Mul" in post17)
    check("T17 IntDiv present","IntDiv" in post17)

    # ── T18: for range, unsupported body (if inside) → TranslationError ──
    print("T18: if inside for-range → TranslationError")
    src18 = """
def cond_sum(n: int) -> int:
    total = 0
    for i in range(n):
        if i > 0:
            total += i
    return total
"""
    try:
        with_src(src18, "cond_sum")
        check("T18 if-in-for raises", False, "should have raised")
    except TranslationError as e:
        check("T18 if-in-for raises", True, str(e)[:60])

    # ── T19: len() builtin ────────────────────────────────────────────────
    print("T19: len(seq) → SeqLen")
    src19 = """
def count(items: int, n: int) -> int:
    return len(items)
"""
    # 'items' is typed Int, so len → SeqLen
    impl19 = with_src_clean(src19, "count")
    post19 = json.dumps(impl19["post"])
    check("T19 SeqLen in post", "SeqLen" in post19)

    # ── T20: abs() builtin ────────────────────────────────────────────────
    print("T20: abs(x) → Abs")
    src20 = """
def magnitude(x: int) -> int:
    return abs(x)
"""
    impl20 = with_src_clean(src20, "magnitude")
    post20 = json.dumps(impl20["post"])
    check("T20 Abs in post", "Abs" in post20)

    # ── T21: max() builtin ────────────────────────────────────────────────
    print("T21: max(a, b) → closed-form with Abs")
    src21 = """
def bigger(a: int, b: int) -> int:
    return max(a, b)
"""
    impl21 = with_src_clean(src21, "bigger")
    post21 = json.dumps(impl21["post"])
    check("T21 Abs in post",    "Abs" in post21,   "max uses |a-b|")
    check("T21 IntDiv in post", "IntDiv" in post21, "max uses /2")

    # ── T22: min() builtin ────────────────────────────────────────────────
    print("T22: min(a, b) → closed-form with Abs")
    src22 = """
def smaller(a: int, b: int) -> int:
    return min(a, b)
"""
    impl22 = with_src_clean(src22, "smaller")
    post22 = json.dumps(impl22["post"])
    check("T22 Abs in post",    "Abs" in post22)
    check("T22 Sub in post",    "Sub" in post22)

    # ── T23: for range followed by normal statements ───────────────────────
    print("T23: for-range followed by assignment + return")
    src23 = """
def sum_then_double(step: int, n: int) -> int:
    total = 0
    for i in range(n):
        total += step
    total *= 2
    return total
"""
    try:
        impl23 = with_src_clean(src23, "sum_then_double")
        post23 = json.dumps(impl23["post"])
        # post should encode (0 + n*step) * 2 = Mul[Add[...], IntLit 2]
        # but AugAssign *= is not supported — expect TranslationError
        check("T23 Mul in post", "Mul" in post23)
    except TranslationError:
        # *= is not in the supported augmented ops
        check("T23 unsupported *= raises", True)

    # ── T24: range(a, b) — constant body ─────────────────────────────────
    print("T24: for i in range(a, b): total += step  →  total + (b-a)*step")
    src24 = """
def range_ab(total: int, a: int, b: int, step: int) -> int:
    for i in range(a, b):
        total += step
    return total
"""
    impl24 = with_src_clean(src24, "range_ab")
    post24 = json.dumps(impl24["post"])
    check("T24 Mul in post",  "Mul" in post24, "(b-a)*step must appear")
    check("T24 Sub in post",  "Sub" in post24, "b-a must appear")
    check("T24 no ForAll",    "ForAll" not in post24)

    # ── T25: range(a, b) — sum of loop variable ───────────────────────────
    print("T25: for i in range(a, b): acc += i  →  acc + (b-a)*a + (b-a)*(b-a-1)//2")
    src25 = """
def range_ab_sum(a: int, b: int) -> int:
    acc = 0
    for i in range(a, b):
        acc += i
    return acc
"""
    impl25 = with_src_clean(src25, "range_ab_sum")
    post25 = json.dumps(impl25["post"])
    check("T25 IntDiv in post", "IntDiv" in post25, "triangular number needs IntDiv")
    check("T25 Sub in post",    "Sub" in post25,    "b-a needs Sub")

    # ── T26: nested for-range loops must be rejected (B-nested) ─────────
    print("T26: nested for-range loops must raise TranslationError")
    src26 = """
def nested_const(m: int, n: int) -> int:
    acc = 0
    for i in range(m):
        for j in range(n):
            acc += 1
    return acc
"""
    try:
        with_src_clean(src26, "nested_const")
        check("T26 nested for raises TranslationError", False, "did not raise")
    except TranslationError as e:
        check("T26 nested for raises TranslationError", True, str(e)[:60])

    # ── T27: range(a, b, 1) explicit step=1 ─────────────────────────────
    print("T27: range(a, b, 1) treated same as range(a, b)")
    src27 = """
def explicit_step(a: int, b: int) -> int:
    total = 0
    for i in range(a, b, 1):
        total += 1
    return total
"""
    impl27 = with_src_clean(src27, "explicit_step")
    post27 = json.dumps(impl27["post"])
    check("T27 Sub in post", "Sub" in post27, "b-a needs Sub")

    # ── T28: post-loop use of loop variable → TranslationError ───────────
    print("T28: using loop var after loop → TranslationError")
    src28 = """
def use_after_loop(n: int) -> int:
    for i in range(n):
        pass
    return i
"""
    # This uses 'pass' which isn't supported (falls under unsupported stmts)
    # so the error fires before the post-loop check. Use a valid loop first.
    src28b = """
def use_after_loop2(n: int) -> int:
    total = 0
    for i in range(n):
        total += 1
    return i
"""
    try:
        with_src(src28b, "use_after_loop2")
        check("T28 post-loop var raises", False, "should have raised")
    except TranslationError as e:
        check("T28 post-loop var raises", True, str(e)[:60])

    # ── D5: two increments per iteration must BOTH count ────────────────
    print("D5: loop body increments twice — both must count")
    srcD5 = """
def twice(n: int) -> int:
    s = 0
    for i in range(n):
        s += 1
        s += 1
    return s
"""
    srcD5_once = """
def once(n: int) -> int:
    s = 0
    for i in range(n):
        s += 1
    return s
"""
    implD5  = with_src_clean(srcD5, "twice")
    implD5o = with_src_clean(srcD5_once, "once")
    p2 = json.dumps(implD5["post"]); p1 = json.dumps(implD5o["post"])
    check("D5 posts differ",      p2 != p1)
    check("D5 two Mul increments", p2.count('"Mul"') == p1.count('"Mul"') + 1,
          f"once={p1.count(chr(34)+'Mul'+chr(34))} twice={p2.count(chr(34)+'Mul'+chr(34))}")

    # ── D6: cross-variable accumulation uses in-loop value ───────────────
    print("D6: s += 1; t += s — t must see s's per-iteration growth")
    srcD6 = """
def two(n: int) -> int:
    s = 0
    t = 0
    for i in range(n):
        s += 1
        t += s
    return t
"""
    srcD6_zero = """
def twoz(n: int) -> int:
    s = 0
    t = 0
    for i in range(n):
        s += 1
        t += 0
    return t
"""
    implD6 = with_src_clean(srcD6, "two")
    p6 = json.dumps(implD6["post"])
    implD6z = with_src_clean(srcD6_zero, "twoz")
    check("D6 differs from +=0", json.dumps(implD6["post"]) != json.dumps(implD6z["post"]))
    check("D6 triangular IntDiv", '"IntDiv"' in p6, "Σk term needs IntDiv")
    check("D6 m*s0 term present", p6.count('"Mul"') >= 2,
          "m*pre(s) and Δs*Σk Mul terms must both appear")
    check("D6 mentions s0 base",  '"IntLit": 0' in p6 and '"IntLit": 1' in p6)

    # ── D7: negative iteration count must clamp to zero ──────────────────
    print("D7: loop count clamped via max(0, end-start)")
    srcD7 = """
def loop(n: int, c: int) -> int:
    s = 0
    for i in range(n):
        s += c
    return s
"""
    srcD7ab = """
def loopab(a: int, b: int, c: int) -> int:
    s = 0
    for i in range(a, b):
        s += c
    return s
"""
    p7  = json.dumps(with_src_clean(srcD7,   "loop")["post"])
    p7b = json.dumps(with_src_clean(srcD7ab, "loopab")["post"])
    check("D7 range(n) Abs clamp",   '"Abs"' in p7,  "count=max(0,n) needs Abs")
    check("D7 range(n) IntDiv",     '"IntDiv"' in p7)
    check("D7 range(a,b) Abs clamp",'"Abs"' in p7b, "count=max(0,b-a) needs Abs")

    # ── D8: fall-through branch must be rejected ─────────────────────────
    print("D8: branch without return raises; both-return control still passes")
    srcD8 = """
def noret(x: int) -> int:
    if x > 0:
        return 1
"""
    try:
        with_src(srcD8, "noret")
        check("D8 fallthrough raises", False, "should have raised TranslationError")
    except TranslationError as e:
        check("D8 fallthrough raises", True, str(e)[:60])
    srcD8c = """
def both(x: int) -> int:
    if x > 0:
        return 1
    else:
        return 0
"""
    implD8c = with_src_clean(srcD8c, "both")
    check("D8 control translates", len(implD8c["returns"]) == 1)

    # ── extra: self-referencing assignment inside loop is rejected ──────
    print("DX: s = s + 1 inside loop raises (per-iteration growth, not final value)")
    srcSelf = """
def selfref(n: int) -> int:
    s = 0
    for i in range(n):
        s = s + 1
    return s
"""
    try:
        with_src(srcSelf, "selfref")
        check("DX self-assign raises", False, "should have raised TranslationError")
    except TranslationError as e:
        check("DX self-assign raises", True, str(e)[:60])

    # ── summary ───────────────────────────────────────────────────────────────
    total = len(_results)
    passed = sum(_results)
    print(f"\n{'='*40}")
    print(f"  {passed}/{total} tests passed")
    if passed == total:
        print(f"  \033[32mALL PASS\033[0m")
    else:
        print(f"  \033[31m{total-passed} FAILED\033[0m")
    print(f"{'='*40}")
    return passed == total


if __name__ == "__main__":
    ok = run_all()
    sys.exit(0 if ok else 1)
