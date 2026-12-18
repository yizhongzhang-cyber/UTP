-- UTP Verify: Lean 4 proof certificate base
-- Auto-generated theorem files (`import Mathlib.Tactic`) stand alone;
-- this file defines semantic types used in Phase 2 (Farkas certificates).
--
-- Phase 1 theorems use only `omega` and need no definitions from here.
-- Phase 2 will add `FarkasCert` checker + soundness proof.

import Mathlib.Tactic

namespace UtpCert

/-!
## Phase 1 — omega-based certificates

Each emitted `.lean` file contains theorems of this shape:

```lean
theorem foo_check_inv (x y z : Int)
    (h_pre_0 : x ≥ 0) (h_pre_1 : y ≤ x)
    (h_post_0 : z = x - y)
    (h_inv_viol : ¬ z ≥ 0) : False := by
  omega
```

`omega` is complete for linear integer arithmetic (Presburger arithmetic),
so every valid UTP Design invariant over Int variables can be verified this way.
-/

/-!
## Phase 2 — Farkas certificate reconstruction (placeholder)

A *Farkas certificate* for an infeasibility claim
  `¬ ∃ x : ℤⁿ, ∀ i, aᵢ · x + bᵢ ≤ 0`
consists of positive rational multipliers c₁, …, cₘ such that
  Σ cᵢ · (aᵢ · x + bᵢ) ≥ 1   for all x,
which is a contradiction.

For integer programs the multipliers can be scaled to integers.
-/

/-- One linear constraint `Σ coeffs[j] * vars[j] + const ≤ 0`. -/
structure LinConstraint where
  /-- Coefficients for each variable (indexed by position). -/
  coeffs : List Int
  /-- Constant term. -/
  const  : Int
  deriving Repr, DecidableEq

/-- A Farkas refutation certificate.
    `hyp_indices` selects which hypotheses participate;
    `multipliers` are the corresponding positive integer multipliers.
    Soundness theorem (Phase 2 TODO): if `check cert hyps = true` then
    the selected hypotheses are jointly unsatisfiable. -/
structure FarkasCert where
  hyp_indices  : List Nat
  multipliers  : List Int
  deriving Repr

/-- Placeholder checker — always returns false until Phase 2 fills this in. -/
def FarkasCert.check (_cert : FarkasCert) (_hyps : List LinConstraint) : Bool :=
  false

-- TODO Phase 2: prove
-- theorem FarkasCert.sound (cert : FarkasCert) (hyps : List LinConstraint)
--     (h : cert.check hyps = true) :
--     ¬ ∃ (vals : List Int), hyps.all (fun c =>
--       (c.coeffs.zipWith (· * ·) vals).sum + c.const ≤ 0) := by
--   sorry

end UtpCert
