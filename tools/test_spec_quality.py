"""
Tests for tools/spec_quality.py
Run:  python tools/test_spec_quality.py
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from spec_quality import score_spec, LOW_QUALITY_THRESHOLD

PASS = "\033[32mPASS\033[0m"
FAIL = "\033[31mFAIL\033[0m"

_results = []


def check(name, cond, msg=""):
    tag = PASS if cond else FAIL
    print(f"  {tag}  {name}" + (f" — {msg}" if msg else ""))
    _results.append(cond)


def run_all():
    # ── T1: strong spec scores 1.0 ─────────────────────────────────
    print("T1: strong transfer spec → high score")
    good = {
        "name": "transfer",
        "params": [
            {"name": "from_balance", "ty": "Int"},
            {"name": "to_balance", "ty": "Int"},
            {"name": "amount", "ty": "Int"},
        ],
        "returns": [
            {"name": "new_from", "ty": "Int"},
            {"name": "new_to", "ty": "Int"},
        ],
        "pre": {
            "And": [
                {"Cmp": {"lhs": {"Var": "from_balance"}, "op": "Ge", "rhs": {"IntLit": 0}}},
                {"Cmp": {"lhs": {"Var": "amount"}, "op": "Le", "rhs": {"Var": "from_balance"}}},
                {"Cmp": {"lhs": {"Var": "amount"}, "op": "Gt", "rhs": {"IntLit": 0}}},
            ]
        },
        "post": {
            "And": [
                {"Cmp": {"lhs": {"PrimedVar": "new_from"}, "op": "Eq",
                         "rhs": {"Sub": [{"Var": "from_balance"}, {"Var": "amount"}]}}},
                {"Cmp": {"lhs": {"PrimedVar": "new_to"}, "op": "Eq",
                         "rhs": {"Add": [{"Var": "to_balance"}, {"Var": "amount"}]}}},
            ]
        },
    }
    r = score_spec(good)
    check("T1 overall >= 0.9", r.overall >= 0.9, str(r.overall))
    check("T1 not low quality", not r.low_quality)
    check("T1 no post notes", len(r.post_notes) == 0)
    # to_balance is not mentioned in pre (pre only guards from_balance and amount) —
    # the scorer correctly notes this mild gap; the spec is still high quality overall.
    check("T1 pre_strength >= 0.85", r.pre_strength >= 0.85, str(r.pre_strength))

    # ── T2: trivial post → LOW ─────────────────────────────────────
    print("T2: trivial post → low quality")
    bad = {
        "name": "trivial",
        "params": [{"name": "x", "ty": "Int"}],
        "returns": [{"name": "r", "ty": "Int"}],
        "pre": "True",
        "post": "True",
    }
    r2 = score_spec(bad)
    check("T2 post_coverage == 0.0", r2.post_coverage == 0.0)
    check("T2 low quality", r2.low_quality)
    check("T2 note mentions True", any("True" in n for n in r2.post_notes))

    # ── T3: post missing a return var → deducted ───────────────────
    print("T3: uncovered return variable deducted")
    partial = {
        "name": "partial",
        "params": [{"name": "a", "ty": "Int"}, {"name": "b", "ty": "Int"}],
        "returns": [{"name": "x", "ty": "Int"}, {"name": "y", "ty": "Int"}],
        "pre": {"Cmp": {"lhs": {"Var": "a"}, "op": "Ge", "rhs": {"IntLit": 0}}},
        "post": {"Cmp": {"lhs": {"PrimedVar": "x"}, "op": "Eq", "rhs": {"Var": "a"}}},
    }
    r3 = score_spec(partial)
    check("T3 post < 1.0", r3.post_coverage < 1.0)
    check("T3 note names y", any("y" in n for n in r3.post_notes))

    # ── T4: identity clause (r' = r) deducted ──────────────────────
    print("T4: identity equation deducted")
    ident = {
        "name": "identity",
        "params": [{"name": "x", "ty": "Int"}],
        "returns": [{"name": "r", "ty": "Int"}],
        "pre": {"Cmp": {"lhs": {"Var": "x"}, "op": "Ge", "rhs": {"IntLit": 0}}},
        "post": {"Cmp": {"lhs": {"PrimedVar": "r"}, "op": "Eq", "rhs": {"Var": "r"}}},
    }
    r4 = score_spec(ident)
    check("T4 post < 1.0", r4.post_coverage < 1.0)
    check("T4 note mentions identity", any("identity" in n for n in r4.post_notes))

    # ── T5: pre=True with Int params → mild deduction ──────────────
    print("T5: open pre with Int params deducted")
    openint = {
        "name": "openint",
        "params": [{"name": "a", "ty": "Int"}, {"name": "b", "ty": "Int"}],
        "returns": [{"name": "r", "ty": "Int"}],
        "pre": "True",
        "post": {"Cmp": {"lhs": {"PrimedVar": "r"}, "op": "Eq", "rhs": {"Var": "a"}}},
    }
    r5 = score_spec(openint)
    check("T5 pre < 1.0", r5.pre_strength < 1.0)
    check("T5 note mentions Int", any("Int" in n for n in r5.pre_notes))

    # ── T6: pre=True with only Str params → near-full score ────────
    print("T6: open pre with Str-only params mostly fine")
    stronly = {
        "name": "stronly",
        "params": [{"name": "s", "ty": "Str"}],
        "returns": [{"name": "r", "ty": "Str"}],
        "pre": "True",
        "post": {"Cmp": {"lhs": {"PrimedVar": "r"}, "op": "Eq", "rhs": {"Var": "s"}}},
    }
    r6 = score_spec(stronly)
    check("T6 pre_strength == 0.9", r6.pre_strength == 0.9, str(r6.pre_strength))
    check("T6 not low", not r6.low_quality)

    # ── T7: uncovered Int param in pre → deducted ──────────────────
    print("T7: Int param unmentioned in pre deducted")
    unmentioned = {
        "name": "unmentioned",
        "params": [{"name": "a", "ty": "Int"}, {"name": "b", "ty": "Int"}],
        "returns": [{"name": "r", "ty": "Int"}],
        "pre": {"Cmp": {"lhs": {"Var": "a"}, "op": "Ge", "rhs": {"IntLit": 0}}},
        "post": {"Cmp": {"lhs": {"PrimedVar": "r"}, "op": "Eq",
                         "rhs": {"Div": [{"Var": "a"}, {"Var": "b"}]}}},
    }
    r7 = score_spec(unmentioned)
    check("T7 pre < 1.0", r7.pre_strength < 1.0)
    check("T7 note names b", any("b" in n for n in r7.pre_notes))

    # ── T8: threshold constant in range ────────────────────────────
    print("T8: threshold sane")
    check("T8 0 < threshold < 1", 0.0 < LOW_QUALITY_THRESHOLD < 1.0,
          str(LOW_QUALITY_THRESHOLD))

    # ── T9: trivial post + open Int pre → LOW overall ───────────────
    print("T9: combined weak spec → low quality")
    weak = {
        "name": "weak",
        "params": [{"name": "a", "ty": "Int"}, {"name": "b", "ty": "Int"}],
        "returns": [{"name": "r", "ty": "Int"}],
        "pre": "True",
        "post": "True",
    }
    r9 = score_spec(weak)
    check("T9 overall < threshold", r9.overall < LOW_QUALITY_THRESHOLD)
    check("T9 low quality", r9.low_quality)

    # ── T10: scores bounded to [0,1] ───────────────────────────────
    print("T10: bounds")
    for res in (r, r2, r3, r4, r5, r6, r7, r9):
        ok = all(0.0 <= v <= 1.0 for v in (res.post_coverage, res.pre_strength, res.overall))
        if not ok:
            check("T10 bounds", False, f"out of range: {res}")
            break
    else:
        check("T10 bounds", True)

    # ── summary ───────────────────────────────────────────────────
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
    sys.exit(0 if run_all() else 1)
