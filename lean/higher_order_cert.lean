-- Higher-Order Programs: Bounded Checks Insufficient for Universal Halting
-- ========================================================================
-- Reference: Hoare & He, UTP (1998), Chapter 7 (Higher-order designs).
--
-- Claims formalised (Lean 4.36.0 core, no Mathlib):
--
--   HO1. Higher-order design model: pre/post parameterised by a callback
--        (Nat → Nat); higher-order refinement quantifies over all callbacks.
--
--   HO2. Separating instance: for the spec whose postcondition is
--        "the callback halts on every input", no finite bound B suffices —
--        for every B there exists a callback that passes all n ≤ B checks
--        but diverges at B+1 (concrete diagonalisation, machine-checked).
--        NOTE: this establishes that bounded first-order queries cannot
--        cover this particular higher-order postcondition.  A general
--        reduction-impossibility or Π₂-completeness result is not proved
--        here and is left as future work.
--
--   HO3. Practical scope boundary: the tool must report "out of scope"
--        for higher-order specs; it cannot produce a proof or counterexample.
--        The tool's first-order linear arithmetic coverage is complete
--        within the linear-arithmetic fragment only — no claim of general
--        completeness is made.
-- ========================================================================

set_option linter.unusedVariables false

-- ---------------------------------------------------------------------------
-- HO1. Higher-order Design model
-- ---------------------------------------------------------------------------

/-- A first-order design: pre/post over Nat states. -/
structure D1 where
  pre  : Nat → Prop
  post : Nat → Nat → Prop

/-- A higher-order design: pre/post involve a callback (Nat → Nat). -/
structure DHO where
  pre  : (Nat → Nat) → Nat → Prop
  post : (Nat → Nat) → Nat → Nat → Prop

/-- Higher-order refinement: for EVERY callback f. -/
def HORefines (spec impl : DHO) : Prop :=
  ∀ (f : Nat → Nat),
    (∀ x, spec.pre f x → impl.pre f x) ∧
    (∀ x y, impl.pre f x → impl.post f x y → spec.post f x y)

-- ---------------------------------------------------------------------------
-- HO2. Separating instance: "callback terminates on all inputs"
-- ---------------------------------------------------------------------------

/-- The "universally terminating callback" property: f halts on every n.
    We model halting as Reach0 from the termination file (inline here). -/
inductive Halts (f : Nat → Nat) : Nat → Prop
  | zero : Halts f 0
  | succ {n} (hlt : f n < n) (ih : Halts f (f n)) : Halts f n

/-- A higher-order spec whose postcondition is "callback halts everywhere". -/
def specHalting : DHO where
  pre  := fun _ _ => True
  post := fun f _ _ => ∀ n, Halts f n

/-- A trivial higher-order implementation: accepts the same, claims same. -/
def implHalting : DHO where
  pre  := fun _ _ => True
  post := fun f _ _ => ∀ n, Halts f n

/-- HORefines holds for this pair (trivially — same spec). -/
theorem ho_refines_trivial : HORefines specHalting implHalting := by
  intro f
  exact ⟨fun x _ => trivial, fun x y _ h => h⟩

/-- A "first-order reduction" of HORefines specHalting to a family of
    first-order obligations would be a function that, given a bound B,
    produces a first-order obligation whose truth at B implies the full
    higher-order conclusion.  We show no such finite family suffices:
    for each finite bound B there exists a callback that passes all
    B-bounded checks but does NOT terminate on B+1. -/

-- For every bound B, the function f_B = (fun n => if n ≤ B then 0 else n)
-- appears to terminate up to B but diverges at B+1.
def fBad (B : Nat) : Nat → Nat :=
  fun n => if n ≤ B then 0 else n

theorem fBad_small (B n : Nat) (hn : n ≤ B) : fBad B n = 0 := by
  simp [fBad, hn]

theorem fBad_large (B n : Nat) (hn : B < n) : fBad B n = n := by
  simp [fBad]
  omega

/-- fBad B terminates on every n ≤ B (reaches 0 in one step or is 0). -/
theorem fBad_halts_small (B : Nat) : ∀ n, n ≤ B → Halts (fBad B) n := by
  intro n hn
  rcases Nat.eq_zero_or_pos n with h | hpos
  · rw [h]; exact Halts.zero
  · apply Halts.succ
    · rw [fBad_small B n hn]; omega
    · rw [fBad_small B n hn]; exact Halts.zero

/-- fBad B does NOT terminate at B+1 (it maps B+1 to itself, looping). -/
theorem fBad_does_not_halt_succ (B : Nat) : ¬ Halts (fBad B) (B + 1) := by
  intro h
  cases h with
  | succ hlt _ =>
    have : fBad B (B + 1) = B + 1 := fBad_large B (B + 1) (by omega)
    rw [this] at hlt
    exact absurd hlt (by omega)

/-- The separation theorem: no finite bound B makes the B-bounded checks
    sufficient.  For every B there is a callback that passes all n ≤ B
    checks but fails at B+1.
    NOTE: this proves bounded checks are insufficient for this specific
    postcondition.  It does not establish a general reduction-impossibility
    result between higher-order refinement and first-order SMT. -/
theorem bounded_checks_insufficient :
    ∀ (B : Nat),
    ∃ (f : Nat → Nat),
      (∀ n, n ≤ B → Halts f n) ∧
      ¬ (∀ n, Halts f n) := by
  intro B
  exact ⟨fBad B,
    fBad_halts_small B,
    fun hall => fBad_does_not_halt_succ B (hall (B + 1))⟩

-- ---------------------------------------------------------------------------
-- HO3. Practical scope boundary
-- ---------------------------------------------------------------------------

-- Bounded (first-order-style) checks cannot cover the universal halting
-- postcondition: for every bound B there is a separating callback that
-- passes all n ≤ B checks and diverges at B+1 (theorem below).  The tool
-- therefore reports "out of scope" for higher-order specs rather than
-- attempting a bounded approximation.

/-- Concrete instance at bound 0: a callback that halts on 0 but not on 1. -/
theorem ho_separation_B0 :
    ∃ f : Nat → Nat,
      (∀ n, n ≤ 0 → Halts f n) ∧ ¬ (∀ n, Halts f n) :=
  bounded_checks_insufficient 0

-- Summary
theorem ho_boundary :
    -- (1) HO refinement is well-typed (no syntactic problem)
    HORefines specHalting implHalting
    -- (2) For every bound, a separating callback exists
    ∧ (∀ B, ∃ f : Nat → Nat,
        (∀ n, n ≤ B → Halts f n) ∧ ¬ (∀ n, Halts f n))
    -- (3) Concrete separating instance at bound 0 exists
    ∧ (∃ f : Nat → Nat,
        (∀ n, n ≤ 0 → Halts f n) ∧ ¬ (∀ n, Halts f n)) :=
  ⟨ho_refines_trivial, bounded_checks_insufficient, ho_separation_B0⟩
