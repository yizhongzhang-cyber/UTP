-- Probabilistic Programs: UTP Design Embedding into pGCL (Problem 03)
-- =====================================================================
-- Reference: McIver & Morgan, "Abstraction, Refinement and Proof for
--            Probabilistic Systems" (2005).
--
-- Claims formalised (Lean 4.36.0 + Mathlib4):
--
--   P1. Probabilistic design model: a pGCL-style design associating each
--       input state with a measure over output states (pre/post + kernel).
--   P2. Deterministic UTP Design embeds via Dirac delta (special case);
--       wp of the lifted design equals point evaluation.
--   P3. wp is monotone in the reward function (all PDesign instances).
--   P4. Relational (nondeterministic) UTP Design embeds via counting
--       measure restricted to the post-image (liftRelational); its total
--       mass at state s is the counting measure of the post-image
--       (counting-normalisation embedding).
--   P5. Deterministic embedding is a DEGENERATE CASE of the relational
--       embedding: on the singleton post-relation, the relational kernel
--       equals the Dirac kernel (measure equality, machine-checked), so
--       wp agrees with point evaluation there as well.
-- =====================================================================

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

set_option linter.unusedVariables false

open MeasureTheory ENNReal Set

-- ---------------------------------------------------------------------------
-- P1. Probabilistic design model
-- ---------------------------------------------------------------------------

/-- A pGCL-style design over state type S:
    pre, a state-indexed measure kernel, and a classical postcondition. -/
structure PDesign (S : Type*) [MeasurableSpace S] where
  pre    : S → Prop
  kernel : S → Measure S
  post   : S → S → Prop

-- ---------------------------------------------------------------------------
-- P2. Deterministic design via Dirac delta
-- ---------------------------------------------------------------------------

noncomputable def liftDeterministic {S : Type*} [MeasurableSpace S]
    (pre : S → Prop) (f : S → S) : PDesign S where
  pre    := pre
  kernel := fun s => Measure.dirac (f s)
  post   := fun s s' => s' = f s

/-- Dirac kernel has total mass 1. -/
theorem lift_total_mass {S : Type*} [MeasurableSpace S]
    (pre : S → Prop) (f : S → S) (s : S) :
    (liftDeterministic pre f).kernel s univ = 1 := by
  simp [liftDeterministic, IsProbabilityMeasure.measure_univ]

-- ---------------------------------------------------------------------------
-- P3. Weakest pre-expectation
-- ---------------------------------------------------------------------------

noncomputable def wp {S : Type*} [MeasurableSpace S]
    (pd : PDesign S) (e : S → ℝ≥0∞) (s : S) : ℝ≥0∞ :=
  ∫⁻ s', e s' ∂(pd.kernel s)

theorem wp_mono {S : Type*} [MeasurableSpace S]
    (pd : PDesign S) {e e' : S → ℝ≥0∞}
    (h : ∀ s, e s ≤ e' s) (s : S) : wp pd e s ≤ wp pd e' s :=
  lintegral_mono h

theorem wp_zero {S : Type*} [MeasurableSpace S]
    (pd : PDesign S) (s : S) : wp pd (fun _ => 0) s = 0 := by simp [wp]

theorem wp_one_eq_mass {S : Type*} [MeasurableSpace S]
    (pd : PDesign S) (s : S) :
    wp pd (fun _ => 1) s = pd.kernel s univ := by simp [wp]

theorem wp_dirac {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (pre : S → Prop) (f : S → S) (e : S → ℝ≥0∞) (s : S) :
    wp (liftDeterministic pre f) e s = e (f s) := by
  simp [wp, liftDeterministic, lintegral_dirac (f s) e]

-- ---------------------------------------------------------------------------
-- P4. Relational (nondeterministic) design via counting-measure restriction
-- ---------------------------------------------------------------------------

/-- A relational UTP design: precondition + post-relation. -/
structure RelDesign (S : Type*) [MeasurableSpace S] where
  pre  : S → Prop
  post : S → S → Prop

/-- The post-image of state s under a relational design is measurable
    (side condition for the counting-measure embedding). -/
def RelPostMeasurable {S : Type*} [MeasurableSpace S]
    (post : S → S → Prop) : Prop :=
  ∀ s, MeasurableSet {s' | post s s'}

/-- Singleton post-relations are measurable. -/
theorem singleton_post_measurable {S : Type*}
    [MeasurableSpace S] [MeasurableSingletonClass S] (f : S → S) :
    RelPostMeasurable (fun (a : S) (b : S) => b = f a) := by
  intro s
  have he : ({s' : S | s' = f s} : Set S) = {f s} := by ext x; simp
  rw [he]
  exact measurableSet_singleton (f s)

/-- Relational-design embedding: the kernel at s is the counting measure
    restricted to the measurable post-image of s. -/
noncomputable def liftRelational {S : Type*} [MeasurableSpace S]
    (pre : S → Prop) (post : S → S → Prop)
    (_hmeas : RelPostMeasurable post) : PDesign S where
  pre    := pre
  kernel := fun s => Measure.count.restrict {s' | post s s'}
  post   := post

/-- wp of the relational embedding is monotone (instance of P3). -/
theorem wp_relational_mono {S : Type*} [MeasurableSpace S]
    (pre : S → Prop) (post : S → S → Prop)
    (hmeas : RelPostMeasurable post)
    {e e' : S → ℝ≥0∞} (h : ∀ s, e s ≤ e' s) (s : S) :
    wp (liftRelational pre post hmeas) e s ≤
    wp (liftRelational pre post hmeas) e' s :=
  wp_mono _ h s

/-- Total mass of the relational kernel at s equals the counting measure of
    the post-image: the embedding assigns one unit of mass per post-state. -/
theorem relational_kernel_mass {S : Type*} [MeasurableSpace S]
    (pre : S → Prop) (post : S → S → Prop)
    (hmeas : RelPostMeasurable post) (s : S) :
    (liftRelational pre post hmeas).kernel s univ =
    Measure.count {s' : S | post s s'} := by
  show (Measure.count.restrict {s' | post s s'}) univ = _
  rw [Measure.restrict_apply (MeasurableSet.univ)]
  simp

-- ---------------------------------------------------------------------------
-- P5. Deterministic embedding is a degenerate relational embedding
-- ---------------------------------------------------------------------------

/-- The counting measure restricted to a singleton equals the Dirac measure
    (measure equality via set-wise agreement on measurable sets). -/
theorem count_restrict_singleton {S : Type*}
    [MeasurableSpace S] [MeasurableSingletonClass S] (y : S) :
    (Measure.count.restrict ({y} : Set S) : Measure S) = Measure.dirac y := by
  ext A hA
  rw [Measure.restrict_apply hA, Measure.dirac_apply y A]
  by_cases hy : y ∈ A
  · have hsi : A ∩ {y} = {y} :=
      Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hy)
    rw [hsi, Measure.count_singleton]
    simp [hy]
  · have hsi : A ∩ {y} = (∅ : Set S) := by ext x; simp [hy]
    rw [hsi]
    simp [hy]

/-- On the singleton post-relation, the relational kernel equals the Dirac
    kernel of the deterministic embedding. -/
theorem liftRelational_singleton_kernel {S : Type*}
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (pre : S → Prop) (f : S → S) (s : S) :
    (liftRelational pre (fun _ b => b = f _)
      (singleton_post_measurable f)).kernel s =
    (liftDeterministic pre f).kernel s := by
  have he : ({s' : S | s' = f s} : Set S) = {f s} := by ext x; simp
  show (Measure.count.restrict ({s' | s' = f s} : Set S) : Measure S) = _
  rw [he]
  exact count_restrict_singleton (f s)

/-- Consequently wp agrees with point evaluation on the singleton
    post-relation: the classical deterministic case is recovered as the
    degenerate relational case. -/
theorem wp_relational_singleton {S : Type*}
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (pre : S → Prop) (f : S → S) (e : S → ℝ≥0∞) (s : S) :
    wp (liftRelational pre (fun _ b => b = f _)
      (singleton_post_measurable f)) e s = e (f s) := by
  have hk := liftRelational_singleton_kernel pre f s
  show ∫⁻ s', e s' ∂(liftRelational pre _ _).kernel s = _
  rw [hk, liftDeterministic]
  exact lintegral_dirac (f s) e

-- ---------------------------------------------------------------------------
-- Summary theorem
-- ---------------------------------------------------------------------------

theorem pgcl_embedding_summary
    {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (pre : S → Prop) (f : S → S)
    (e e' : S → ℝ≥0∞) (s : S) (hmono : ∀ x, e x ≤ e' x) :
    -- (1) Dirac kernel has mass 1
    (liftDeterministic pre f).kernel s univ = 1
    -- (2) wp monotone
    ∧ wp (liftDeterministic pre f) e s ≤ wp (liftDeterministic pre f) e' s
    -- (3) wp of Dirac = point evaluation
    ∧ wp (liftDeterministic pre f) e s = e (f s)
    -- (4) relational kernel on singleton = Dirac kernel
    ∧ (liftRelational pre (fun _ b => b = f _)
        (singleton_post_measurable f)).kernel s =
      (liftDeterministic pre f).kernel s
    -- (5) wp of relational singleton embedding = point evaluation
    ∧ wp (liftRelational pre (fun _ b => b = f _)
        (singleton_post_measurable f)) e s = e (f s) :=
  ⟨lift_total_mass pre f s,
   wp_mono (liftDeterministic pre f) hmono s,
   wp_dirac pre f e s,
   liftRelational_singleton_kernel pre f s,
   wp_relational_singleton pre f e s⟩
