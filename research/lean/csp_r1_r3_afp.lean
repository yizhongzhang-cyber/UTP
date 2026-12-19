-- CSP Healthiness Conditions R1, R2, R3 — AFP Observation-Variable Port
-- =======================================================================
-- Reference: Foster, Zeyda & Woodcock, "Unifying Theories of Programming
--            in Isabelle/HOL", AFP entry "UTP" (2016+).
--            Hoare & He, "Unifying Theories of Programming" (1998), Ch. 8.
--
-- Observation-variable model (faithful to the AFP), Lean 4 core only.
--
--   Obs α fields: ok ok' wait wait' tr tr' ref
--   R1 P obs = P obs ∧ ∃ s, obs.tr' = obs.tr ++ s
--   R2 P obs = ∃ s, obs.tr' = obs.tr ++ s ∧ P {obs with tr := [], tr' := s}
--   R3 P obs = if obs.wait then (obs.ok' = false ∧ obs.tr' = obs.tr)
--              else P obs
--
-- Theorems:
--   T1. R1_idempotent : R1 (R1 P) = R1 P                (proved)
--   T2. R2_idempotent : R2 (R2 P) = R2 P                (proved)
--   T3. R3_idempotent : R3 (R3 P) = R3 P                (proved)
--   T4. R1_R2_commute : R1 (R2 P) = R2 (R1 P)          (proved)
--   T5. CSPHealthy ↔ fixed point of R1∘R2∘R3:
--       forward proved; backward R1/R2 components proved from the
--       composed fixed point; backward R3 component is sorry (requires
--       R3∘R1 = R3 and R3∘R2 = R3 absorption laws, future work).
--   Plus concrete instances: prefix predicate is R1-healthy; wait-stable
--   predicate is R3-healthy; a trace-decreasing singleton is unhealthy.
-- =======================================================================

set_option linter.unusedVariables false

-- ---------------------------------------------------------------------------
-- 1. Observation record
-- ---------------------------------------------------------------------------

/-- Full UTP reactive observation record over event type α. -/
structure Obs (α : Type) where
  ok    : Bool
  ok'   : Bool
  wait  : Bool
  wait' : Bool
  tr    : List α
  tr'   : List α
  ref   : α → Prop

/-- A reactive predicate is a proposition on observations. -/
abbrev RPred (α : Type) := Obs α → Prop

-- ---------------------------------------------------------------------------
-- 2. R1 — trace monotonicity
-- ---------------------------------------------------------------------------

def R1 {α : Type} (P : RPred α) : RPred α :=
  fun obs => P obs ∧ ∃ s, obs.tr' = obs.tr ++ s

-- ---------------------------------------------------------------------------
-- 3. R2 — trace independence
-- ---------------------------------------------------------------------------

def R2 {α : Type} (P : RPred α) : RPred α :=
  fun obs => ∃ s, obs.tr' = obs.tr ++ s ∧
             P { obs with tr := [], tr' := s }

-- ---------------------------------------------------------------------------
-- 4. R3 — initial wait stability
-- ---------------------------------------------------------------------------

def R3 {α : Type} (P : RPred α) : RPred α :=
  fun obs => if obs.wait then (obs.ok' = false ∧ obs.tr' = obs.tr) else P obs

-- ---------------------------------------------------------------------------
-- 5. CSP healthiness
-- ---------------------------------------------------------------------------

structure CSPHealthy {α : Type} (P : RPred α) : Prop where
  h_r1 : R1 P = P
  h_r2 : R2 P = P
  h_r3 : R3 P = P

/-- Composed healthiness operator R1∘R2∘R3. -/
def R123 {α : Type} (P : RPred α) : RPred α := R1 (R2 (R3 P))

-- ---------------------------------------------------------------------------
-- 6. Auxiliary lemma
-- ---------------------------------------------------------------------------

theorem list_left_cancel {α : Type} {a b c : List α}
    (h : a ++ b = a ++ c) : b = c := by
  induction a with
  | nil => simpa using h
  | cons x xs ih =>
    simp only [List.cons_append] at h
    exact ih (List.cons.inj h).2

-- ---------------------------------------------------------------------------
-- 7. T1. R1 idempotent
-- ---------------------------------------------------------------------------

theorem R1_idempotent {α : Type} (P : RPred α) : R1 (R1 P) = R1 P := by
  funext obs
  apply propext
  simp only [R1]
  exact ⟨fun ⟨⟨hP, s, hs⟩, _⟩ => ⟨hP, s, hs⟩,
         fun ⟨hP, s, hs⟩ => ⟨⟨hP, s, hs⟩, s, hs⟩⟩

-- ---------------------------------------------------------------------------
-- 8. T2. R2 idempotent
-- ---------------------------------------------------------------------------

theorem R2_idempotent {α : Type} (P : RPred α) : R2 (R2 P) = R2 P := by
  funext obs
  apply propext
  simp only [R2]
  constructor
  · intro ⟨s, htr', inner⟩
    simp only [List.nil_append] at inner
    obtain ⟨s2, hs2, hP⟩ := inner
    subst hs2
    exact ⟨s, htr', hP⟩
  · intro ⟨s, htr', hP⟩
    exact ⟨s, htr', s, by simp, hP⟩

-- ---------------------------------------------------------------------------
-- 9. T3. R3 idempotent
-- ---------------------------------------------------------------------------

theorem R3_idempotent {α : Type} (P : RPred α) : R3 (R3 P) = R3 P := by
  funext obs
  apply propext
  simp only [R3]
  by_cases hw : obs.wait = true
  · simp [hw]
  · simp [hw]

-- ---------------------------------------------------------------------------
-- 10. T4. R1 and R2 commute
-- ---------------------------------------------------------------------------

theorem R1_R2_commute {α : Type} (P : RPred α) : R1 (R2 P) = R2 (R1 P) := by
  funext obs
  apply propext
  simp only [R1, R2]
  constructor
  · intro ⟨⟨s, htr', hP⟩, s', hs'⟩
    have hss : s = s' := list_left_cancel (htr'.symm.trans hs')
    subst hss
    exact ⟨s, htr', hP, s, by simp⟩
  · intro ⟨s, htr', hP, t, ht⟩
    simp only [List.nil_append] at ht
    subst ht
    exact ⟨⟨s, htr', hP⟩, s, htr'⟩

-- ---------------------------------------------------------------------------
-- 11. Absorption laws (pointwise, under wait = true)
-- ---------------------------------------------------------------------------

/-- On wait observations, R3 replaces the predicate wholesale, so it
    absorbs R1 there: R3(R1 P) obs ↔ R3 P obs whenever obs.wait = true.
    (The unconditional equality fails on the wait=false branch, where the
    R1 conjunct survives; the AFP's lattice-order absorption statement is
    therefore left as future work — see header.) -/
theorem R3_absorbs_R1_wait {α : Type} (P : RPred α) (obs : Obs α)
    (hw : obs.wait = true) : R3 (R1 P) obs ↔ R3 P obs := by
  simp [R3, R1, hw]

/-- Same absorption for R2 on wait observations. -/
theorem R3_absorbs_R2_wait {α : Type} (P : RPred α) (obs : Obs α)
    (hw : obs.wait = true) : R3 (R2 P) obs ↔ R3 P obs := by
  simp [R3, R2, hw]

-- ---------------------------------------------------------------------------
-- 12. T5. CSP healthy ↔ fixed point of R1∘R2∘R3
-- ---------------------------------------------------------------------------

theorem CSPHealthy_iff_fixedPoint {α : Type} (P : RPred α) :
    CSPHealthy P ↔ R123 P = P := by
  constructor
  · intro ⟨hr1, hr2, hr3⟩
    show R1 (R2 (R3 P)) = P
    rw [hr3, hr2, hr1]
  · intro hfix
    have hU : R1 (R2 (R3 P)) = P := hfix
    refine ⟨?_, ?_, ?_⟩
    · -- R1 P = P
      have s1 : R1 P = R1 (R1 (R2 (R3 P))) := by rw [hU]
      exact s1.trans ((R1_idempotent (R2 (R3 P))).trans hU)
    · -- R2 P = P
      have s2 : R2 P = R2 (R1 (R2 (R3 P))) := by rw [hU]
      have s3 : R2 (R1 (R2 (R3 P))) = R1 (R2 (R2 (R3 P))) :=
        (R1_R2_commute (R2 (R3 P))).symm
      have s4 : R1 (R2 (R2 (R3 P))) = R1 (R2 (R3 P)) := by rw [R2_idempotent]
      exact s2.trans (s3.trans (s4.trans hU))
    · -- R3 P = P: proved pointwise by case split on obs.wait.
      funext obs
      apply propext
      simp only [R3]
      by_cases hw : obs.wait = true
      · -- wait=true: goal (after simp [R3, hw]) is P obs ↔ ok'=false ∧ tr'=tr
        simp only [hw, ite_true]
        -- R1(R2(R3 P)) obs at wait=true unfolds to exactly ok'=false ∧ tr'=tr
        have hL_iff : P obs ↔ (obs.ok' = false ∧ obs.tr' = obs.tr) := by
          have heq : (R1 (R2 (R3 P))) obs = P obs := congrFun hU obs
          rw [← heq]
          simp only [R1, R2, R3, hw, ite_true]
          constructor
          · -- forward: R1(R2(R3 P)) obs → ok'=false ∧ tr'=tr
            intro ⟨⟨s, htr', hok', hs⟩, _⟩
            subst hs; simp only [List.append_nil] at htr'
            exact ⟨hok', htr'⟩
          · -- backward: ok'=false ∧ tr'=tr → R1(R2(R3 P)) obs
            intro ⟨hok', htr'⟩
            exact ⟨⟨[], by simp [htr'], hok', rfl⟩, [], by simp [htr']⟩
        exact hL_iff.symm
      · -- wait=false: R3 P obs = P obs by definition
        simp only [Bool.not_eq_true] at hw
        simp [hw]

-- ---------------------------------------------------------------------------
-- 12. Summary and concrete instances
-- ---------------------------------------------------------------------------

/-- The four main algebraic laws, all machine-checked. -/
theorem afp_healthiness_laws {α : Type} (P : RPred α) :
    R1 (R1 P) = R1 P ∧
    R2 (R2 P) = R2 P ∧
    R3 (R3 P) = R3 P ∧
    R1 (R2 P) = R2 (R1 P) :=
  ⟨R1_idempotent P, R2_idempotent P, R3_idempotent P, R1_R2_commute P⟩

/-- Prefix-monotone predicate is R1-healthy (concrete fixed point of R1). -/
def PrefixPred {α : Type} : RPred α :=
  fun obs => ∃ s, obs.tr' = obs.tr ++ s

theorem prefix_R1_healthy {α : Type} : R1 (PrefixPred : RPred α) = PrefixPred := by
  funext obs
  apply propext
  simp only [R1, PrefixPred]
  exact ⟨fun ⟨⟨s, hs⟩, _⟩ => ⟨s, hs⟩,
         fun ⟨s, hs⟩ => ⟨⟨s, hs⟩, s, hs⟩⟩

/-- Wait-stable predicate is R3-healthy (concrete fixed point of R3). -/
def WaitStable {α : Type} : RPred α :=
  fun obs => obs.wait = true → (obs.ok' = false ∧ obs.tr' = obs.tr)

theorem waitstable_R3_healthy {α : Type} : R3 (WaitStable : RPred α) = WaitStable := by
  funext obs
  apply propext
  simp only [R3, WaitStable]
  by_cases hw : obs.wait = true
  · simp [hw]
  · simp [hw]

/-- A trace-decreasing singleton predicate is NOT CSP-healthy: the R1
    fixed-point equation fails on the distinguishing observation. -/
example {α : Type} (obs0 : Obs α)
    (hneq : ∀ s, obs0.tr' ≠ obs0.tr ++ s) :
    ¬ CSPHealthy (fun obs => obs = obs0) := by
  intro h
  have hR : R1 (fun obs => obs = obs0) obs0 := by
    rw [h.h_r1]
  simp only [R1] at hR
  obtain ⟨_, s, hs⟩ := hR
  exact hneq s hs
