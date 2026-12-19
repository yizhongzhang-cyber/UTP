-- Termination / Total Correctness — Lean 4 Port (Problem 01)
-- ==========================================================
-- Reference: Hoare & He, UTP (1998), designs and total correctness;
--            Manna & Pnueli, well-founded termination measures.
--
-- Claims formalised (Lean 4.36.0 core, no Mathlib):
--
--   T1. Measure termination: any update f with 0 < n → f n < n reaches 0
--       from every start value (inductive Reach0 witness).
--   T2. refine_total_sound: partial refinement obligations + termination
--       evidence imply the spec's total-correctness conclusion.
--   T3. obligations_do_not_imply_total: without termination evidence the
--       obligations admit a concrete divergence countermodel — the tool's
--       soundness gap, now machine-checked.
--   T4. Core mechanism demo: `termination_by` / structural recursion.
-- ==========================================================

set_option linter.unusedVariables false

-- ---------------------------------------------------------------------------
-- T1. Measure termination via inductive reachability
-- ---------------------------------------------------------------------------

/-- `Reach0 f n`: starting from n and repeatedly applying f we can reach 0.
    The inductive witness doubles as a termination certificate. -/
inductive Reach0 (f : Nat → Nat) : Nat → Prop
  | base : Reach0 f 0
  | step {n : Nat} (hpos : 0 < n) (hdec : f n < n) (ih : Reach0 f (f n)) :
      Reach0 f n

/-- Every strictly-decreasing-on-positives update terminates. -/
theorem measure_terminates (f : Nat → Nat)
    (hdec : ∀ n, 0 < n → f n < n) :
    ∀ n, Reach0 f n := by
  have bound : ∀ N : Nat, ∀ k, k < N → Reach0 f k := by
    intro N
    induction N with
    | zero =>
      intro k hk
      exact absurd hk (by omega)
    | succ N ih =>
      intro k hk
      by_cases hk0 : k = N
      · rw [hk0]
        by_cases h0 : N = 0
        · rw [h0]; exact Reach0.base
        · have hpos : 0 < N := by omega
          have h1 : f N < N := hdec N hpos
          have h2 : f N < N + 1 := by omega
          exact Reach0.step hpos h1 (ih (f N) (by omega))
      · have hlt : k < N := by omega
        exact ih k hlt
  intro n
  exact bound (n + 1) n (by omega)

-- ---------------------------------------------------------------------------
-- T2. Design model: partial obligations vs. total correctness
-- ---------------------------------------------------------------------------

/-- UTP design over Nat states: precondition and postcondition. -/
structure D where
  pre  : Nat → Prop
  post : Nat → Nat → Prop

/-- The tool's two refinement obligations (partial correctness shape). -/
def RefinesObl (spec impl : D) : Prop :=
  (∀ x, spec.pre x → impl.pre x) ∧
  (∀ x y, impl.pre x → impl.post x y → spec.post x y)

/-- Soundness: partial obligations + termination/existence evidence for the
    implementation imply the spec's total-correctness conclusion. -/
theorem refine_total_sound (spec impl : D)
    (href : RefinesObl spec impl)
    (hpost : ∀ x, impl.pre x → ∃ y, impl.post x y) :
    ∀ x, spec.pre x → ∃ y, spec.post x y := by
  intro x hspec
  have hi : impl.pre x := href.1 x hspec
  obtain ⟨y, hy⟩ := hpost x hi
  exact ⟨y, href.2 x y hi hy⟩

-- ---------------------------------------------------------------------------
-- T3. The gap exhibit: obligations hold, total correctness fails
-- ---------------------------------------------------------------------------

/-- spec accepts and promises everything. -/
def specAll : D where
  pre  := fun _ => True
  post := fun _ _ => True

/-- impl accepts everything but establishes no final state (diverges). -/
def implDiverges : D where
  pre  := fun _ => True
  post := fun _ _ => False

/-- The tool's obligations hold for this pair (post-strengthening vacuous). -/
theorem gap_obligations_hold : RefinesObl specAll implDiverges := by
  refine ⟨fun x _ => trivial, ?_⟩
  intro x y _ hpost
  exact False.elim hpost

/-- No final state satisfies the diverging implementation's postcondition. -/
theorem gap_total_fails : ¬ (∃ y, implDiverges.post 0 y) := by
  intro ⟨y, hy⟩
  exact False.elim hy

/-- Combined boundary statement: obligations alone do not give total
    correctness — a concrete divergence countermodel exists. -/
theorem obligations_do_not_imply_total :
    ¬ (∀ spec impl : D, RefinesObl spec impl →
        ∀ x, spec.pre x → ∃ y, impl.post x y) := by
  intro h
  exact gap_total_fails (h specAll implDiverges gap_obligations_hold 0 trivial)

-- ---------------------------------------------------------------------------
-- T4. Core mechanism demo
-- ---------------------------------------------------------------------------

/-- Structural recursion: terminates by construction, reduces by rfl. -/
def countdown : Nat → Nat
  | 0 => 0
  | n + 1 => countdown n

/-- Well-founded recursion on a measure: the core `termination_by` mechanism
    that UTP termination evidence would feed into. -/
def halfDown (n : Nat) : Nat :=
  if h : n = 0 then 0 else halfDown (n / 2)
  termination_by n
  decreasing_by omega

/-- Fuel-bounded iterator: an executable termination certificate. -/
def iterateFuel (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | fuel + 1, x => iterateFuel f fuel (f x)

example : countdown 5 = 0 := rfl
example : countdown 0 = 0 := rfl
example : iterateFuel (fun n => n / 2) 3 7 = 0 := rfl
example : iterateFuel (fun n => n / 2) 0 7 = 7 := rfl

-- ---------------------------------------------------------------------------
-- Summary theorem mirroring the documented boundary
-- ---------------------------------------------------------------------------

theorem termination_boundary :
    -- (1) Soundness on terminating programs
    (∀ spec impl : D, RefinesObl spec impl →
        (∀ x, impl.pre x → ∃ y, impl.post x y) →
        ∀ x, spec.pre x → ∃ y, spec.post x y)
    -- (2) Termination evidence cannot be dropped (countermodel exists)
    ∧ ¬ (∀ spec impl : D, RefinesObl spec impl →
          ∀ x, spec.pre x → ∃ y, impl.post x y)
    -- (3) Measure termination always yields a Reach0 witness
    ∧ (∀ f : Nat → Nat, (∀ n, 0 < n → f n < n) → ∀ n, Reach0 f n) :=
  ⟨fun spec impl href hpost => refine_total_sound spec impl href hpost,
    obligations_do_not_imply_total,
    fun f => measure_terminates f⟩
