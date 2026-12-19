-- CSP Composable Refinement Monotonicity
-- ========================================
-- Stand-alone file (no imports from csp_r1_r3).
-- Proves that the shuffle / interleaving product is monotone
-- under trace-language refinement, and lifts that to the AFP
-- observation-variable layer via liftTrace.
--
-- Key theorems:
--   shuffle_mono             : P1 ⊑ Q1 → P2 ⊑ Q2 → shuffle P1 P2 ⊑ shuffle Q1 Q2
--   liftTrace_refines_mono   : P ⊑ Q → ∀ obs, liftTrace P obs → liftTrace Q obs
--   compositionality_boundary: bounded(N) ⊑ bounded(M) when N ≤ M
--   csp_composable_summary   : aggregates all results
--
-- Zero sorry. Lean 4.37.1 core only (no Mathlib).
-- ========================================

set_option linter.unusedVariables false

-- ---------------------------------------------------------------------------
-- 1. Trace model
-- ---------------------------------------------------------------------------

abbrev Trace := List Nat

/-- A process is a predicate on finite traces. -/
abbrev Process := Trace → Prop

/-- Refinement: P ⊑ Q iff every trace in P is also in Q. -/
def Refines (P Q : Process) : Prop := ∀ t, P t → Q t

-- ---------------------------------------------------------------------------
-- 2. Interleaving / shuffle product
-- ---------------------------------------------------------------------------

/-- t is a valid interleaving of p and q. -/
inductive isInterleaving : Trace → Trace → Trace → Prop
  | nil   : isInterleaving [] [] []
  | left  {a p q t} : isInterleaving p q t → isInterleaving (a :: p) q (a :: t)
  | right {a p q t} : isInterleaving p q t → isInterleaving p (a :: q) (a :: t)

/-- Shuffle product: traces that are interleavings of a P-trace and a Q-trace. -/
def shuffle (P Q : Process) : Process :=
  fun t => ∃ p q, P p ∧ Q q ∧ isInterleaving p q t

-- ---------------------------------------------------------------------------
-- 3. Monotonicity of shuffle under refinement
-- ---------------------------------------------------------------------------

/-- If P1 ⊑ Q1 and P2 ⊑ Q2, then shuffle P1 P2 ⊑ shuffle Q1 Q2.
    Proof: any interleaving of a P1-trace and a P2-trace is, by refinement,
    also an interleaving of a Q1-trace and a Q2-trace. -/
theorem shuffle_mono {P1 Q1 P2 Q2 : Process}
    (h1 : Refines P1 Q1) (h2 : Refines P2 Q2) :
    Refines (shuffle P1 P2) (shuffle Q1 Q2) := by
  intro t ⟨p, q, hp, hq, hil⟩
  exact ⟨p, q, h1 p hp, h2 q hq, hil⟩

-- ---------------------------------------------------------------------------
-- 4. AFP observation-variable layer
-- ---------------------------------------------------------------------------

/-- Minimal AFP observation record for the bridge. -/
structure AFP_Obs where
  tr   : List Nat
  tr'  : List Nat
  wait : Bool
  ok'  : Bool

/-- The bridge embedding: liftTrace P obs iff the relative suffix tr'−tr ∈ P. -/
def liftTrace (P : Process) : AFP_Obs → Prop :=
  fun obs => ∃ s, obs.tr' = obs.tr ++ s ∧ P s

-- ---------------------------------------------------------------------------
-- 5. liftTrace is monotone in P
-- ---------------------------------------------------------------------------

/-- If P ⊑ Q in the trace model, then liftTrace P ⊆ liftTrace Q pointwise. -/
theorem liftTrace_refines_mono {P Q : Process}
    (h : Refines P Q) : ∀ obs, liftTrace P obs → liftTrace Q obs := by
  intro obs ⟨s, hs, hPs⟩
  exact ⟨s, hs, h s hPs⟩

-- ---------------------------------------------------------------------------
-- 6. Compositionality boundary: bounded process refinement
-- ---------------------------------------------------------------------------

/-- The bounded BMC process at depth N: traces of length ≤ N. -/
def bounded (N : Nat) : Process := fun t => t.length ≤ N

/-- bounded N ⊑ bounded M whenever N ≤ M. -/
theorem compositionality_boundary {N M : Nat} (hNM : N ≤ M) :
    Refines (bounded N) (bounded M) := by
  intro t ht
  exact Nat.le_trans ht hNM

/-- Corollary: shuffle bounded(N) P ⊑ shuffle bounded(M) P when N ≤ M. -/
theorem shuffle_bounded_mono {N M : Nat} (P : Process) (hNM : N ≤ M) :
    Refines (shuffle (bounded N) P) (shuffle (bounded M) P) :=
  shuffle_mono (compositionality_boundary hNM) (fun _ h => h)

-- ---------------------------------------------------------------------------
-- 7. Refinement is a preorder
-- ---------------------------------------------------------------------------

theorem refines_refl (P : Process) : Refines P P :=
  fun _ h => h

theorem refines_trans {P Q R : Process}
    (hPQ : Refines P Q) (hQR : Refines Q R) : Refines P R :=
  fun t h => hQR t (hPQ t h)

-- ---------------------------------------------------------------------------
-- 8. Summary theorem
-- ---------------------------------------------------------------------------

/-- Aggregated composable-refinement results (all machine-checked, zero sorry). -/
theorem csp_composable_summary :
    -- shuffle monotonicity
    (∀ (P1 Q1 P2 Q2 : Process),
        Refines P1 Q1 → Refines P2 Q2 →
        Refines (shuffle P1 P2) (shuffle Q1 Q2))
    -- liftTrace monotonicity
    ∧ (∀ (P Q : Process), Refines P Q →
        ∀ obs, liftTrace P obs → liftTrace Q obs)
    -- bounded refinement monotone in depth
    ∧ (∀ N M : Nat, N ≤ M → Refines (bounded N) (bounded M))
    -- shuffle compositionality boundary
    ∧ (∀ N M : Nat, ∀ P : Process, N ≤ M →
        Refines (shuffle (bounded N) P) (shuffle (bounded M) P))
    -- refinement is a preorder
    ∧ (∀ P : Process, Refines P P)
    ∧ (∀ P Q R : Process, Refines P Q → Refines Q R → Refines P R) :=
  ⟨fun P1 Q1 P2 Q2 h1 h2 => shuffle_mono h1 h2,
   fun P Q h obs hp => liftTrace_refines_mono h obs hp,
   fun N M hNM => compositionality_boundary hNM,
   fun N M P hNM => shuffle_bounded_mono P hNM,
   refines_refl,
   fun P Q R hPQ hQR => refines_trans hPQ hQR⟩
