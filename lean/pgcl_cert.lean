-- Probabilistic Programs: pGCL Embedding in UTP (Problem 03)
-- ============================================================
-- Reference: McIver & Morgan, "Abstraction, Refinement and Proof for
--            Probabilistic Systems" (2005); UTP Ch.10.
--
-- Claims formalised (Lean 4.36.0 + Mathlib4 v4.36.0):
--
--   P1. Probabilistic design model: a pGCL design associates a Markov kernel
--       (state → probability distribution over state) with a pre/post pair.
--   P2. Classical UTP Design is a special case: Dirac delta kernel.
--   P3. Weakest pre-expectation wp pd e s = ∫⁺ s', e s' ∂(pd.kernel s)
--       is monotone in e.
--   P4. For a Dirac kernel, wp equals point evaluation (classical case).
-- ============================================================

import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

set_option linter.unusedVariables false

open MeasureTheory ENNReal

-- ---------------------------------------------------------------------------
-- P1. Probabilistic design model
-- ---------------------------------------------------------------------------

/-- A pGCL design over state type S:
    - `pre`    : classical precondition on the input state
    - `kernel` : for each input state, a sub-probability kernel (measure on S)
    - `post`   : classical postcondition (the "surely" event) -/
structure PDesign (S : Type*) [MeasurableSpace S] where
  pre    : S → Prop
  kernel : S → Measure S
  post   : S → S → Prop

-- ---------------------------------------------------------------------------
-- P2. Classical UTP design as a special case (Dirac delta)
-- ---------------------------------------------------------------------------

/-- A classical deterministic design lifted to a pDesign via Dirac delta. -/
noncomputable def liftDeterministic {S : Type*} [MeasurableSpace S]
    (pre : S → Prop)
    (f   : S → S)
    : PDesign S where
  pre    := pre
  kernel := fun s => Measure.dirac (f s)
  post   := fun s s' => s' = f s

/-- The lifted design's kernel is a probability measure (mass = 1).
    Uses IsProbabilityMeasure instance for Measure.dirac. -/
theorem lift_total_mass {S : Type*} [MeasurableSpace S]
    (pre : S → Prop) (f : S → S) (s : S) :
    (liftDeterministic pre f).kernel s Set.univ = 1 := by
  simp [liftDeterministic, IsProbabilityMeasure.measure_univ]

-- ---------------------------------------------------------------------------
-- P3. Weakest pre-expectation transformer
-- ---------------------------------------------------------------------------

/-- wp pd e s = ∫⁺ s', e s' ∂(pd.kernel s)   (Lebesgue integral in ℝ≥0∞) -/
noncomputable def wp {S : Type*} [MeasurableSpace S]
    (pd : PDesign S) (e : S → ℝ≥0∞) (s : S) : ℝ≥0∞ :=
  ∫⁻ s', e s' ∂(pd.kernel s)

/-- wp is monotone in the reward function: e ≤ e' → wp pd e ≤ wp pd e'. -/
theorem wp_mono {S : Type*} [MeasurableSpace S]
    (pd : PDesign S) {e e' : S → ℝ≥0∞}
    (h : ∀ s, e s ≤ e' s) (s : S) :
    wp pd e s ≤ wp pd e' s :=
  lintegral_mono h

/-- wp of the constant-0 reward is 0. -/
theorem wp_zero {S : Type*} [MeasurableSpace S]
    (pd : PDesign S) (s : S) :
    wp pd (fun _ => 0) s = 0 := by simp [wp]

/-- wp of the constant-1 reward equals the total mass of the kernel. -/
theorem wp_one_eq_mass {S : Type*} [MeasurableSpace S]
    (pd : PDesign S) (s : S) :
    wp pd (fun _ => 1) s = pd.kernel s Set.univ := by
  simp [wp]

-- ---------------------------------------------------------------------------
-- P4. Classical UTP design ↪ pGCL (Dirac = point evaluation)
-- ---------------------------------------------------------------------------

/-- For a Dirac kernel, wp equals point evaluation at f(s):
    ∫⁺ s', e s' ∂(δ_{f(s)}) = e (f s). -/
theorem wp_dirac {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (pre : S → Prop) (f : S → S) (e : S → ℝ≥0∞) (s : S) :
    wp (liftDeterministic pre f) e s = e (f s) := by
  simp [wp, liftDeterministic, lintegral_dirac (f s) e]

/-- Classical UTP is a special case of pGCL:
    wp of the lifted design equals classical postcondition evaluation. -/
theorem classical_is_special_case
    {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (pre : S → Prop) (f : S → S) (e : S → ℝ≥0∞) (s : S) :
    wp (liftDeterministic pre f) e s = e (f s) :=
  wp_dirac pre f e s

-- ---------------------------------------------------------------------------
-- Summary theorem
-- ---------------------------------------------------------------------------

theorem pgcl_embedding_summary
    {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (pre : S → Prop) (f : S → S)
    (e e' : S → ℝ≥0∞) (s : S) (hmono : ∀ x, e x ≤ e' x) :
    -- (1) Dirac kernel is a probability measure
    (liftDeterministic pre f).kernel s Set.univ = 1
    -- (2) wp is monotone in the reward
    ∧ wp (liftDeterministic pre f) e s ≤ wp (liftDeterministic pre f) e' s
    -- (3) wp of Dirac = point evaluation (classical UTP case)
    ∧ wp (liftDeterministic pre f) e s = e (f s) :=
  ⟨lift_total_mass pre f s,
   wp_mono (liftDeterministic pre f) hmono s,
   wp_dirac pre f e s⟩
