"""
spec_quality.py — Spec quality scorer for UTP Design JSON (v0.6.0).

Scores a synthesised spec on two axes:
  post_coverage  — how much of the output space the postcondition pins down
  pre_strength   — how much the precondition constrains the input space

Both scores are in [0.0, 1.0]; the overall quality score is their average.
A score below `threshold` (default 0.6) is flagged as LOW and triggers
the automatic `--voted` path in project_scan / run.

Usage
-----
    from spec_quality import score_spec, LOW_QUALITY_THRESHOLD
    result = score_spec(design_json)
    if result.overall < LOW_QUALITY_THRESHOLD:
        # trigger --voted

    # or CLI:
    python tools/spec_quality.py path/to/spec.json
"""

import json
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Optional

# ------------------------------------------------------------------
# Public threshold
# ------------------------------------------------------------------

LOW_QUALITY_THRESHOLD = 0.6   # overall score below this → trigger --voted


# ------------------------------------------------------------------
# Result dataclass
# ------------------------------------------------------------------

@dataclass
class QualityResult:
    post_coverage: float   # 0.0 – 1.0
    pre_strength:  float   # 0.0 – 1.0
    overall:       float   # (post_coverage + pre_strength) / 2
    low_quality:   bool
    post_notes:    list    # human-readable explanations of deductions
    pre_notes:     list


# ------------------------------------------------------------------
# Predicate analysis helpers
# ------------------------------------------------------------------

def _pred_depth(pred) -> int:
    """Recursive depth of a predicate tree (None / "True" / "False" = 0)."""
    if pred is None or isinstance(pred, str):
        return 0
    if isinstance(pred, dict):
        for k, v in pred.items():
            if k == "And" or k == "Or":
                return 1 + max((_pred_depth(c) for c in v), default=0)
            if k == "Not":
                return 1 + _pred_depth(v)
            if k == "Implies":
                return 1 + max(_pred_depth(v[0]), _pred_depth(v[1]))
            if k == "Cmp":
                return 1
        return 1
    return 0


def _pred_clause_count(pred) -> int:
    """Count the number of atomic clauses in a predicate."""
    if pred is None or pred == "True" or pred == "False":
        return 0
    if isinstance(pred, str):
        return 0
    if isinstance(pred, dict):
        if "And" in pred:
            return sum(_pred_clause_count(c) for c in pred["And"])
        if "Or" in pred:
            return sum(_pred_clause_count(c) for c in pred["Or"])
        if "Not" in pred:
            return _pred_clause_count(pred["Not"])
        if "Implies" in pred:
            a, b = pred["Implies"]
            return _pred_clause_count(a) + _pred_clause_count(b)
        if "Cmp" in pred:
            return 1
        if "ForAll" in pred or "Exists" in pred:
            return 1 + _pred_clause_count(pred.get("ForAll", pred.get("Exists", {})).get("body"))
        # Other node types count as 1
        return 1
    return 0


def _collect_primed_vars(pred) -> set:
    """Collect all PrimedVar names referenced in a predicate (post-state outputs)."""
    names = set()
    if isinstance(pred, dict):
        for k, v in pred.items():
            if k == "Cmp":
                _collect_primed_vars_expr(v.get("lhs"), names)
                _collect_primed_vars_expr(v.get("rhs"), names)
            elif k in ("And", "Or"):
                for c in v:
                    names |= _collect_primed_vars(c)
            elif k == "Not":
                names |= _collect_primed_vars(v)
            elif k == "Implies":
                for c in v:
                    names |= _collect_primed_vars(c)
            elif k in ("ForAll", "Exists"):
                names |= _collect_primed_vars(v.get("body", {}))
    return names


def _collect_primed_vars_expr(expr, acc: set):
    if isinstance(expr, dict):
        if "PrimedVar" in expr:
            acc.add(expr["PrimedVar"])
        else:
            for v in expr.values():
                if isinstance(v, (dict, list)):
                    if isinstance(v, list):
                        for item in v:
                            _collect_primed_vars_expr(item, acc)
                    else:
                        _collect_primed_vars_expr(v, acc)


def _post_is_trivial(post) -> bool:
    """True if the postcondition is structurally trivial (True, absent, or single unconstrained cmp)."""
    if post is None or post == "True":
        return True
    if isinstance(post, str) and post.lower() == "true":
        return True
    return False


def _pre_is_trivial(pre) -> bool:
    if pre is None or pre == "True":
        return True
    if isinstance(pre, str) and pre.lower() == "true":
        return True
    return False


def _expr_is_primed_identity(pred, return_names: list) -> bool:
    """True when pred is just PrimedVar = Var (a copy equation, no real constraint)."""
    if isinstance(pred, dict) and "Cmp" in pred:
        cmp = pred["Cmp"]
        if cmp.get("op") == "Eq":
            lhs = cmp.get("lhs", {})
            rhs = cmp.get("rhs", {})
            if isinstance(lhs, dict) and "PrimedVar" in lhs:
                if isinstance(rhs, dict) and "Var" in rhs:
                    if lhs["PrimedVar"] == rhs["Var"]:
                        return True
    return False


def _clauses_of(pred) -> list:
    """Flatten a top-level And into a list of clauses; otherwise return [pred]."""
    if isinstance(pred, dict) and "And" in pred:
        result = []
        for c in pred["And"]:
            result.extend(_clauses_of(c))
        return result
    if pred is None or (isinstance(pred, str) and pred.lower() == "true"):
        return []
    return [pred]


# ------------------------------------------------------------------
# Main scoring logic
# ------------------------------------------------------------------

def score_spec(design: dict) -> QualityResult:
    """Score a UTP Design JSON dict. Returns a QualityResult."""

    post = design.get("post", "True")
    pre  = design.get("pre",  "True")
    returns = design.get("returns", [])
    params  = design.get("params",  [])
    post_notes = []
    pre_notes  = []

    # ── POST COVERAGE ──────────────────────────────────────────────
    post_score = 1.0

    # 1. Trivial post
    if _post_is_trivial(post):
        post_score = 0.0
        post_notes.append("postcondition is True — no output constrained")
    else:
        clauses = _clauses_of(post)
        n_clauses = len(clauses)

        # 2. Count which return variables are pinned in the post
        primed_in_post = _collect_primed_vars(post)
        return_names = [r["name"] for r in returns]
        uncovered = [n for n in return_names if n not in primed_in_post]
        if uncovered:
            penalty = 0.3 * len(uncovered) / max(len(return_names), 1)
            post_score -= penalty
            post_notes.append(
                f"return variable(s) not constrained in post: {', '.join(uncovered)}"
            )

        # 3. Identity clauses (r' = r): constrain nothing
        identity_clauses = sum(
            1 for c in clauses if _expr_is_primed_identity(c, return_names)
        )
        if identity_clauses > 0:
            penalty = 0.2 * identity_clauses / max(n_clauses, 1)
            post_score -= penalty
            post_notes.append(
                f"{identity_clauses} clause(s) are identity equations (r' = r), "
                "which constrain nothing beyond the frame condition"
            )

        # 4. Single clause for multiple returns: probably incomplete
        if len(return_names) > 1 and n_clauses == 1:
            post_score -= 0.2
            post_notes.append(
                f"only 1 postcondition clause for {len(return_names)} return variables — "
                "likely underspecified"
            )

        # 5. No primed vars at all in a non-trivial post
        if not primed_in_post and not _post_is_trivial(post):
            post_score -= 0.4
            post_notes.append(
                "postcondition contains no primed (post-state) variables — "
                "output values are not constrained"
            )

        post_score = max(0.0, min(1.0, post_score))

    # ── PRE STRENGTH ───────────────────────────────────────────────
    pre_score = 1.0

    if _pre_is_trivial(pre):
        # pre = True is not necessarily bad — total functions are fine.
        # But for functions with numeric params (Int) it usually indicates
        # the LLM forgot to guard against division by zero etc.
        int_params = [p for p in params if p.get("ty") == "Int"]
        if int_params:
            pre_score = 0.7  # mild deduction: open domain is risky for Int params
            pre_notes.append(
                f"precondition is True with {len(int_params)} Int parameter(s) — "
                "consider adding domain constraints (e.g. divisor ≠ 0, non-negative inputs)"
            )
        else:
            pre_score = 0.9  # non-Int-only: open domain is usually fine
    else:
        clauses = _clauses_of(pre)
        n_clauses = len(clauses)

        # Count params covered by at least one pre clause
        param_names = {p["name"] for p in params}
        covered_params = set()
        for c in clauses:
            # Traverse Cmp lhs/rhs for Var references
            vars_in_clause = _vars_in_expr(c)
            covered_params |= vars_in_clause & param_names

        uncovered_int_params = [
            p["name"] for p in params
            if p.get("ty") == "Int" and p["name"] not in covered_params
        ]
        if uncovered_int_params:
            penalty = 0.15 * len(uncovered_int_params) / max(len(params), 1)
            pre_score -= penalty
            pre_notes.append(
                f"Int parameter(s) not mentioned in precondition: "
                f"{', '.join(uncovered_int_params)}"
            )

        # Very shallow pre (1 clause, many params) — might be missing guards
        if n_clauses == 1 and len(params) > 2:
            pre_score -= 0.1
            pre_notes.append(
                f"only 1 precondition clause for {len(params)} parameters — "
                "may be missing guards"
            )

        pre_score = max(0.0, min(1.0, pre_score))

    overall = (post_score + pre_score) / 2.0
    low = overall < LOW_QUALITY_THRESHOLD

    return QualityResult(
        post_coverage=round(post_score, 3),
        pre_strength=round(pre_score, 3),
        overall=round(overall, 3),
        low_quality=low,
        post_notes=post_notes,
        pre_notes=pre_notes,
    )


def _vars_in_expr(node) -> set:
    """Collect all Var names in an expression/predicate node."""
    names = set()
    if isinstance(node, dict):
        for k, v in node.items():
            if k == "Var":
                names.add(v)
            elif isinstance(v, dict):
                names |= _vars_in_expr(v)
            elif isinstance(v, list):
                for item in v:
                    names |= _vars_in_expr(item)
    elif isinstance(node, list):
        for item in node:
            names |= _vars_in_expr(item)
    return names


# ------------------------------------------------------------------
# CLI
# ------------------------------------------------------------------

def _fmt(score: float) -> str:
    pct = int(score * 100)
    bar = "█" * (pct // 10) + "░" * (10 - pct // 10)
    return f"{bar} {pct:3d}%"


def main():
    if len(sys.argv) < 2:
        print("Usage: python spec_quality.py <spec.json> [threshold]", file=sys.stderr)
        sys.exit(1)

    path = Path(sys.argv[1])
    threshold = float(sys.argv[2]) if len(sys.argv) > 2 else LOW_QUALITY_THRESHOLD

    design = json.loads(path.read_text(encoding="utf-8"))
    r = score_spec(design)

    name = design.get("name", path.stem)
    verdict = "LOW — recommend --voted" if r.low_quality else "OK"

    print(f"\n  Spec quality: {name}")
    print(f"  {'─'*44}")
    print(f"  Post coverage  {_fmt(r.post_coverage)}")
    for n in r.post_notes:
        print(f"    ⚠ {n}")
    print(f"  Pre strength   {_fmt(r.pre_strength)}")
    for n in r.pre_notes:
        print(f"    ⚠ {n}")
    print(f"  {'─'*44}")
    print(f"  Overall        {_fmt(r.overall)}  → {verdict}")
    print()

    sys.exit(1 if r.low_quality else 0)


if __name__ == "__main__":
    main()
