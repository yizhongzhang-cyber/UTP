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
    check("T1 name",    impl["name"] == "transfer")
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

    # ── T5: function call → TranslationError ─────────────────────────────────
    print("T5: function call → TranslationError")
    src5 = """
def wrap(x: int) -> int:
    return abs(x)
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
