-- UtpFarkas: generic Farkas certificate soundness (Mathlib-enabled layer)
-- ====================================================================
-- Phase 2 deferred item, now unblocked by the Mathlib dependency:
-- the *symbolic-multiplier* Farkas soundness theorem.  During phase 2 the
-- generic statement (multipliers and row coefficients as variables) was
-- downgraded to per-capture instantiation because bare-core `omega` cannot
-- discharge the nonlinear products m·a·v.  With Mathlib's `nlinarith` and
-- `linear_combination` the generic schema closes.
--
-- Schema (3-ary; arity-N via lists is future work):
--   rows   : ∀ i, Σ_j a_ij·v_j ≥ c_i          (h1 h2 h3)
--   mults  : m_i ≥ 0                          (hm1 hm2 hm3)
--   columns: ∀ j, Σ_i m_i·a_ij = 0            (hcol1 hcol2 hcol3)
--   const  : Σ_i m_i·c_i ≥ 1                   (hcst)
--   ⇒ False  (weighted sum of the rows is simultaneously ≥ 1 and exactly 0)
--
-- The captured Z3 lemma `((_ th-lemma arith farkas 1 1 1) …)` of the
-- transfer refinement is an instance of this schema; the instantiation
-- theorem at the bottom re-derives it from the generic one.
--
-- Build/verify: `lake build` (or `lake env lean UtpFarkas.lean`).
-- Unlike lean/*_cert.lean, this file is NOT standalone — it is the
-- research-layer companion of lean/UtpCert.lean.
-- ====================================================================

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

set_option linter.unusedVariables false

/-- Generic 3-row Farkas soundness: non-negative multipliers whose column
    sums vanish and whose combined constant bound is positive turn the three
    row lower bounds into a contradiction. -/
theorem farkas_sound3
    (v1 v2 v3 : Int)
    -- row coefficient triples
    (a11 a12 a13 : Int) (c1 : Int)
    (a21 a22 a23 : Int) (c2 : Int)
    (a31 a32 a33 : Int) (c3 : Int)
    -- multipliers
    (m1 m2 m3 : Int)
    (hm1 : m1 ≥ 0) (hm2 : m2 ≥ 0) (hm3 : m3 ≥ 0)
    -- column cancellation: every variable's weighted coefficient vanishes
    (hcol1 : m1*a11 + m2*a21 + m3*a31 = 0)
    (hcol2 : m1*a12 + m2*a22 + m3*a32 = 0)
    (hcol3 : m1*a13 + m2*a23 + m3*a33 = 0)
    -- combined constant bound is strictly positive
    (hcst : m1*c1 + m2*c2 + m3*c3 ≥ 1)
    -- the rows themselves
    (h1 : a11*v1 + a12*v2 + a13*v3 ≥ c1)
    (h2 : a21*v1 + a22*v2 + a23*v3 ≥ c2)
    (h3 : a31*v1 + a32*v2 + a33*v3 ≥ c3) :
    False := by
  -- Weight each row by its non-negative multiplier.
  have i1 : m1 * (a11*v1 + a12*v2 + a13*v3) ≥ m1 * c1 := by nlinarith
  have i2 : m2 * (a21*v1 + a22*v2 + a23*v3) ≥ m2 * c2 := by nlinarith
  have i3 : m3 * (a31*v1 + a32*v2 + a33*v3) ≥ m3 * c3 := by nlinarith
  -- Sum the weighted rows.
  have s : m1*(a11*v1 + a12*v2 + a13*v3)
        + m2*(a21*v1 + a22*v2 + a23*v3)
        + m3*(a31*v1 + a32*v2 + a33*v3)
        ≥ m1*c1 + m2*c2 + m3*c3 := by nlinarith
  -- The summed left-hand side is identically zero by column cancellation.
  have eq : m1*(a11*v1 + a12*v2 + a13*v3)
        + m2*(a21*v1 + a22*v2 + a23*v3)
        + m3*(a31*v1 + a32*v2 + a33*v3) = 0 := by
    linear_combination v1*hcol1 + v2*hcol2 + v3*hcol3
  rw [eq] at s
  -- 0 ≥ Σ m·c ≥ 1  — contradiction, linear in the opaque m·c atoms.
  omega

/-- Instantiation: the transfer refinement's captured farkas lemma
    (`th-lemma arith farkas 1 1 1`) re-derived through the generic schema.
    Rows: to_balance ≥ 0; amount ≥ 0; ¬(amount + to_balance ≤ -1) rewritten
    as the ≥-row -(amount + to_balance) ≥ 1. Multipliers all 1. -/
theorem transfer_farkas_generic_instance
    (amount to_balance : Int)
    (h0 : to_balance ≥ 0)
    (h1 : amount ≥ 0)
    (h2 : amount + to_balance ≤ -1) :
    False :=
  farkas_sound3
    -- variables: v1 = amount, v2 = to_balance, v3 = 0 (unused)
    amount to_balance 0
    -- row 1: 0·amount + 1·to_balance + 0·0 ≥ 0
    0 1 0 0
    -- row 2: 1·amount + 0·to_balance + 0·0 ≥ 0
    1 0 0 0
    -- row 3: (-1)·amount + (-1)·to_balance + 0·0 ≥ 1  (from h2: a+b ≤ -1 ↔ -(a+b) ≥ 1)
    (-1) (-1) 0 1
    -- multipliers: 1 1 1
    1 1 1
    (by omega) (by omega) (by omega)
    -- column cancellation: v1 col: 0*1+1*1+0*(-1)=0, v2 col: 1*1+0*1+(-1)*1=0, v3: 0
    (by omega) (by omega) (by omega)
    -- constant: 1*0 + 1*0 + 1*1 = 1 ≥ 1
    (by omega)
    -- the three row hypotheses (linear; uses h0/h1/h2 from context)
    (by omega) (by omega) (by omega)
