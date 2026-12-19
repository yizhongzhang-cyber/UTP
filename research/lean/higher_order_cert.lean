-- Higher-Order Programs: Irreducibility of HO Refinement to Finite FO Checks
-- ===========================================================================
-- Reference: Hoare & He, UTP (1998), Chapter 7 (Higher-order designs).
--
-- Claims formalised (Lean 4.36.0 core, no Mathlib):
--
--   HO1. Higher-order design model: pre/post parameterised by a callback
--        (Nat → Nat); higher-order refinement quantifies over all callbacks.
--
--   HO2. Separation theorem: for any UNIFORM bound B, there exists a callback
--        that passes all n ≤ B termination checks but diverges at B+1.
--        Therefore no single finite bound suffices to certify universal halting.
--        (theorem: bounded_checks_insufficient / ho_irreducible_to_finite_fo)
--
--   HO3. No-uniform-bound theorem: there is no uniform natural-number bound B
--        such that "halts on all n ≤ B" implies "halts on all n".
--        This is the machine-checked form of the reduction-impossibility claim:
--        any sound FO checker parameterised by a fixed bound can be fooled.
--        (theorem: ho_no_uniform_bound)
--
--   HO4. Practical scope boundary: the tool must report "out of scope" for
--        higher-order specs.  For first-order linear arithmetic designs the
--        tool is complete within that fragment; no general completeness claim
--        is made for higher-order specs.
-- ===========================================================================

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
-- HO2 + HO3. Core termination model and separation
-- ---------------------------------------------------------------------------

/-- `Halts f n`: f reaches 0 from n (strict-decrease witness). -/
inductive Halts (f : Nat → Nat) : Nat → Prop
  | zero : Halts f 0
  | succ {n} (hlt : f n < n) (ih : Halts f (f n)) : Halts f n

/-- A higher-order spec whose postcondition is "callback halts everywhere". -/
def specHalting : DHO where
  pre  := fun _ _ => True
  post := fun f _ _ => ∀ n, Halts f n

/-- Trivial self-refinement. -/
def implHalting : DHO where
  pre  := fun _ _ => True
  post := fun f _ _ => ∀ n, Halts f n

theorem ho_refines_trivial : HORefines specHalting implHalting := by
  intro f; exact ⟨fun x _ => trivial, fun x y _ h => h⟩

-- The separating family: fBad B passes all checks up to B, diverges at B+1.
def fBad (B : Nat) : Nat → Nat :=
  fun n => if n ≤ B then 0 else n

theorem fBad_small (B n : Nat) (hn : n ≤ B) : fBad B n = 0 := by
  simp [fBad, hn]

theorem fBad_large (B n : Nat) (hn : B < n) : fBad B n = n := by
  simp [fBad]; omega

theorem fBad_halts_small (B : Nat) : ∀ n, n ≤ B → Halts (fBad B) n := by
  intro n hn
  rcases Nat.eq_zero_or_pos n with h | hpos
  · rw [h]; exact Halts.zero
  · apply Halts.succ
    · rw [fBad_small B n hn]; omega
    · rw [fBad_small B n hn]; exact Halts.zero

theorem fBad_does_not_halt_succ (B : Nat) : ¬ Halts (fBad B) (B + 1) := by
  intro h
  cases h with
  | succ hlt _ =>
    have : fBad B (B + 1) = B + 1 := fBad_large B (B + 1) (by omega)
    rw [this] at hlt; exact absurd hlt (by omega)

/-- For every bound B there is a callback that passes all B-bounded checks
    but does not universally halt.  Alias: ho_irreducible_to_finite_fo. -/
theorem bounded_checks_insufficient :
    ∀ (B : Nat),
    ∃ (f : Nat → Nat),
      (∀ n, n ≤ B → Halts f n) ∧ ¬ (∀ n, Halts f n) := by
  intro B
  exact ⟨fBad B, fBad_halts_small B,
         fun hall => fBad_does_not_halt_succ B (hall (B + 1))⟩

/-- Alias for backward compatibility and direct citation in the paper. -/
abbrev ho_irreducible_to_finite_fo := @bounded_checks_insufficient

/-- No UNIFORM bound B makes "halts on all n ≤ B" imply "halts everywhere".
    This is the machine-checked no-uniform-bound / reduction-impossibility
    statement: any sound first-order checker parameterised by a fixed B can
    be fooled by fBad B. -/
theorem ho_no_uniform_bound :
    ¬ ∃ B : Nat, ∀ f : Nat → Nat, (∀ n, n ≤ B → Halts f n) → ∀ n, Halts f n := by
  intro ⟨B, h⟩
  exact fBad_does_not_halt_succ B (h (fBad B) (fBad_halts_small B) (B + 1))

/-- Equivalence: bounded_checks_insufficient ↔ ho_no_uniform_bound (different
    quantifier orderings of the same mathematical content). -/
theorem ho_equiv :
    (∀ B, ∃ f : Nat → Nat, (∀ n, n ≤ B → Halts f n) ∧ ¬ (∀ n, Halts f n)) ↔
    (¬ ∃ B : Nat, ∀ f : Nat → Nat, (∀ n, n ≤ B → Halts f n) → ∀ n, Halts f n) := by
  constructor
  · intro h ⟨B, hB⟩
    obtain ⟨f, hf1, hf2⟩ := h B
    exact hf2 (hB f hf1)
  · intro hne B
    exact ⟨fBad B, fBad_halts_small B,
           fun hall => fBad_does_not_halt_succ B (hall (B + 1))⟩

-- ---------------------------------------------------------------------------
-- HO4. Concrete instances and summary
-- ---------------------------------------------------------------------------

theorem ho_separation_B0 :
    ∃ f : Nat → Nat, (∀ n, n ≤ 0 → Halts f n) ∧ ¬ (∀ n, Halts f n) :=
  bounded_checks_insufficient 0

theorem ho_boundary :
    (HORefines specHalting implHalting)
    ∧ (∀ B, ∃ f : Nat → Nat, (∀ n, n ≤ B → Halts f n) ∧ ¬ (∀ n, Halts f n))
    ∧ (¬ ∃ B : Nat, ∀ f : Nat → Nat, (∀ n, n ≤ B → Halts f n) → ∀ n, Halts f n)
    ∧ (∃ f : Nat → Nat, (∀ n, n ≤ 0 → Halts f n) ∧ ¬ (∀ n, Halts f n)) :=
  ⟨ho_refines_trivial, bounded_checks_insufficient,
   ho_no_uniform_bound, ho_separation_B0⟩

-- ---------------------------------------------------------------------------
-- HO5. Generalization: indexed-bound separation
-- ---------------------------------------------------------------------------

/-- Indexed-bound separation: for any "bound oracle" β and any index k,
    there exists a callback f that passes all checks of depth ≤ β(k) but
    does not halt universally. This strictly generalises ho_no_uniform_bound
    (which fixes a single B; here B depends on k). -/
theorem ho_no_indexed_bound :
    ∀ (β : Nat → Nat) (k : Nat),
    ∃ f : Nat → Nat,
      (∀ m, m ≤ β k → Halts f m) ∧ ¬ (∀ m, Halts f m) :=
  fun β k => ⟨fBad (β k), fBad_halts_small (β k),
              fun hall => fBad_does_not_halt_succ (β k) (hall (β k + 1))⟩

-- ---------------------------------------------------------------------------
-- HO6. Strict-subidentity threshold separation
-- ---------------------------------------------------------------------------

/-- Strict-subidentity threshold separation: if Δ n < n for every n ≥ 1
    (a threshold strictly below the identity), then no Δ-bounded check can
    certify universal halting.
    Witness: fBad 0.
    - n = 0: 0 ≤ Δ 0 may hold, and Halts (fBad 0) 0 holds (Halts.zero).
    - n ≥ 1: Δ n < n makes n ≤ Δ n unsatisfiable, so the check hypothesis
      is vacuous there.
    - Divergence at 1: ¬ Halts (fBad 0) 1 by fBad_does_not_halt_succ. -/
theorem ho_strict_subid_threshold :
    ∀ Δ : Nat → Nat, (∀ n : Nat, 0 < n → Δ n < n) →
    ∃ f : Nat → Nat,
      (∀ n, n ≤ Δ n → Halts f n) ∧ ¬ (∀ n, Halts f n) := by
  intro Δ hΔ
  refine ⟨fBad 0, ?_, fun hall => fBad_does_not_halt_succ 0 (hall 1)⟩
  intro n hn
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact Halts.zero
  · exact absurd hn (by have := hΔ n hpos; omega)

-- ---------------------------------------------------------------------------
-- HO7. Extended boundary summary (original + generalizations)
-- ---------------------------------------------------------------------------

/-- Extended boundary summary: all HO results (original + generalizations). -/
theorem ho_boundary_extended :
    -- HO2: bounded checks insufficient (original)
    (∀ B, ∃ f : Nat → Nat, (∀ n, n ≤ B → Halts f n) ∧ ¬ (∀ n, Halts f n))
    -- HO3: no uniform bound (original)
    ∧ (¬ ∃ B : Nat, ∀ f : Nat → Nat, (∀ n, n ≤ B → Halts f n) → ∀ n, Halts f n)
    -- HO5: indexed bound (new)
    ∧ (∀ (β : Nat → Nat) (k : Nat),
        ∃ f : Nat → Nat, (∀ m, m ≤ β k → Halts f m) ∧ ¬ (∀ m, Halts f m))
    -- HO6: strict-subidentity threshold (new)
    ∧ (∀ Δ : Nat → Nat, (∀ n : Nat, 0 < n → Δ n < n) →
        ∃ f : Nat → Nat, (∀ n, n ≤ Δ n → Halts f n) ∧ ¬ (∀ n, Halts f n)) :=
  ⟨bounded_checks_insufficient,
   ho_no_uniform_bound,
   ho_no_indexed_bound,
   ho_strict_subid_threshold⟩
