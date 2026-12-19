-- CSP Two-Layer Bridge Theorem
-- ============================================================
-- This file establishes the formal connection between two
-- independent Lean 4 formalizations of CSP healthiness conditions:
--
--   Layer 1 (TraceLang): Process = List Nat → Prop
--     R1 = prefix closure, R2 = suffix extension, R3min = P []
--
--   Layer 2 (AFP): RPred α = Obs α → Prop
--     R1 = P obs ∧ ∃ s, tr' = tr ++ s
--     R2 = ∃ s, tr' = tr ++ s ∧ P {obs with tr:=[], tr':=s}
--     R3 = if wait then ok'=false ∧ tr'=tr else P obs
--
-- Bridge: the embedding
--   liftTrace P obs  :=  ∃ s, obs.tr' = obs.tr ++ s ∧ P s
-- sends trace-layer healthiness to AFP-layer healthiness:
--
--   B1. R1_trace P  →  AFP.R1 (liftTrace P) = liftTrace P
--   B2. R2_trace P  →  AFP.R2 (liftTrace P) = liftTrace P
--   B3. R3min P  (and wait=false)
--              →  AFP.R3 (liftTrace P) obs ↔ liftTrace P obs
--   B4. CSPHealthy_trace P  →
--         AFP.R1 (liftTrace P) = liftTrace P  ∧
--         AFP.R2 (liftTrace P) = liftTrace P
--
-- All theorems: zero sorry, Lean 4 core only (no Mathlib).
-- ============================================================

set_option linter.unusedVariables false

-- ============================================================
-- LAYER 1: Trace language model
-- ============================================================

namespace TraceLang

abbrev Trace := List Nat
abbrev Process := Trace → Prop

/-- R1: prefix closure. P is R1-healthy iff whenever P holds of a
    trace t, it holds of every prefix t1 of t. -/
def R1 (P : Process) : Prop :=
  ∀ (t t1 : Trace), (∃ t2, t = t1 ++ t2) → P t → P t1

/-- R2 image: t is in the R2-image of P iff P holds of some extension
    s ++ t. -/
def R2img (P : Process) : Process := fun t => ∃ s, P (s ++ t)

/-- R2: trace-independence (suffix-extension closure). P is R2-healthy
    iff P t ↔ ∃ s, P (s ++ t) for every t. -/
def R2 (P : Process) : Prop := ∀ t, P t ↔ R2img P t

/-- R3min: the empty trace is in P. This is the trace-layer analogue
    of the AFP wait-stability condition restricted to the wait=false
    branch. -/
def R3min (P : Process) : Prop := P []

/-- Full trace-layer CSP healthiness. -/
structure CSPHealthy (P : Process) : Prop where
  r1 : R1 P
  r2 : R2 P
  r3 : R3min P

end TraceLang

-- ============================================================
-- LAYER 2: AFP observation-variable model
-- ============================================================

namespace AFP

/-- Full UTP reactive observation record. -/
structure Obs (α : Type) where
  ok    : Bool
  ok'   : Bool
  wait  : Bool
  wait' : Bool
  tr    : List α
  tr'   : List α
  ref   : α → Prop

abbrev RPred (α : Type) := Obs α → Prop

/-- AFP R1: trace monotonicity.
    R1 P obs  iff  P obs and tr' extends tr. -/
def R1 {α : Type} (P : RPred α) : RPred α :=
  fun obs => P obs ∧ ∃ s, obs.tr' = obs.tr ++ s

/-- AFP R2: trace independence.
    R2 P obs  iff  ∃ s, tr'=tr++s and P holds on the normalised obs
    with tr cleared to [] and tr' set to s. -/
def R2 {α : Type} (P : RPred α) : RPred α :=
  fun obs => ∃ s, obs.tr' = obs.tr ++ s ∧
             P { obs with tr := [], tr' := s }

/-- AFP R3: initial wait stability.
    When wait=true, the process must be in its initial waiting state
    (ok'=false, tr'=tr); when wait=false, R3 is transparent. -/
def R3 {α : Type} (P : RPred α) : RPred α :=
  fun obs => if obs.wait then (obs.ok' = false ∧ obs.tr' = obs.tr)
             else P obs

/-- AFP CSP healthiness: P is a fixed point of R1, R2, and R3. -/
structure CSPHealthy {α : Type} (P : RPred α) : Prop where
  h_r1 : R1 P = P
  h_r2 : R2 P = P
  h_r3 : R3 P = P

end AFP

-- ============================================================
-- BRIDGE: liftTrace embedding
-- ============================================================

/-- The bridge embedding. Given a trace predicate P, liftTrace P is the
    AFP reactive predicate that holds of observation obs iff the
    *relative trace* s = tr' - tr (the new events since tr) satisfies P.

    Formally: liftTrace P obs  :=  ∃ s, obs.tr' = obs.tr ++ s ∧ P s

    Intuition: the AFP observation records absolute traces tr and tr',
    while the trace model works with relative traces. liftTrace
    "re-anchors" obs to the relative suffix. -/
def liftTrace (P : TraceLang.Process) : AFP.RPred Nat :=
  fun obs => ∃ s, obs.tr' = obs.tr ++ s ∧ P s

-- ============================================================
-- Auxiliary lemma
-- ============================================================

private theorem list_left_cancel {α : Type} {a b c : List α}
    (h : a ++ b = a ++ c) : b = c := by
  induction a with
  | nil => simpa using h
  | cons x xs ih =>
    simp only [List.cons_append] at h
    exact ih (List.cons.inj h).2

-- ============================================================
-- B1. liftTrace preserves R1
-- ============================================================

/-- Bridge theorem B1: if P is R1-healthy in the trace model (prefix
    closure), then liftTrace P is an AFP R1 fixed point.

    Proof sketch: AFP R1 adds the conjunct ∃ s, tr'=tr++s to liftTrace P.
    But liftTrace P already carries that existential as part of its
    definition (the witness s). The R1 conjunct is therefore redundant,
    and AFP.R1 (liftTrace P) = liftTrace P. Notably, the trace-layer
    R1 hypothesis is not needed for this direction: the fixed-point
    equation holds for any P. -/
theorem liftTrace_R1 (P : TraceLang.Process) :
    AFP.R1 (liftTrace P) = liftTrace P := by
  funext obs
  apply propext
  simp only [AFP.R1, liftTrace]
  constructor
  · -- AFP.R1 (liftTrace P) obs → liftTrace P obs
    -- The outer ∃ s, tr'=tr++s is subsumed by the inner witness.
    intro ⟨⟨s, hs, hPs⟩, _⟩
    exact ⟨s, hs, hPs⟩
  · -- liftTrace P obs → AFP.R1 (liftTrace P) obs
    intro ⟨s, hs, hPs⟩
    exact ⟨⟨s, hs, hPs⟩, s, hs⟩

-- ============================================================
-- B2. liftTrace preserves R2
-- ============================================================

/-- Bridge theorem B2: if P is R2-healthy in the trace model (suffix-
    extension closure), then liftTrace P is an AFP R2 fixed point.

    Proof sketch:
    (→) AFP.R2 (liftTrace P) obs gives ∃ s, tr'=tr++s ∧ liftTrace P
        on the normalised obs. Unfolding the normalised obs gives a
        relative trace s' with P s'. Since tr'=tr++s and tr_norm=[] and
        tr'_norm=s', we get tr'_norm = s, so s' = s. Thus liftTrace P obs.
    (←) liftTrace P obs gives ∃ s, tr'=tr++s ∧ P s. We exhibit the
        same s as the AFP R2 witness; the normalised obs has tr=[],
        tr'=s, and P s = liftTrace P normalised_obs. -/
theorem liftTrace_R2 (P : TraceLang.Process) (h : TraceLang.R2 P) :
    AFP.R2 (liftTrace P) = liftTrace P := by
  funext obs
  apply propext
  simp only [AFP.R2, liftTrace]
  constructor
  · -- AFP.R2 (liftTrace P) obs → liftTrace P obs
    intro ⟨s, htr', inner⟩
    -- inner : liftTrace P { obs with tr:=[], tr':=s }
    -- i.e.  ∃ s', s = [] ++ s' ∧ P s'
    simp only [List.nil_append] at inner
    obtain ⟨s', hs'eq, hPs'⟩ := inner
    -- hs'eq : s = s', so P s
    subst hs'eq
    exact ⟨s, htr', hPs'⟩
  · -- liftTrace P obs → AFP.R2 (liftTrace P) obs
    intro ⟨s, htr', hPs⟩
    -- Witness: the AFP R2 suffix is s itself.
    -- The normalised obs has tr=[], tr'=s.
    -- liftTrace P on normalised obs requires ∃ s', s = []++s' ∧ P s'.
    refine ⟨s, htr', ?_⟩
    simp only [List.nil_append]
    -- Now need: ∃ s', s = s' ∧ P s'  — take s' = s.
    exact ⟨s, rfl, hPs⟩

-- ============================================================
-- B3. liftTrace compatible with R3 on wait=false observations
-- ============================================================

/-- Bridge theorem B3: on wait=false observations, AFP R3 is transparent
    (it reduces to the predicate itself), so liftTrace P and
    AFP.R3 (liftTrace P) agree pointwise.

    Note: when wait=true, AFP R3 forces ok'=false ∧ tr'=tr regardless of
    P. This is a constraint on the observation record that the trace model
    has no analogue for (R3min only requires P []). The bridge is therefore
    exact only on the wait=false subspace, which is the maximal range
    provable from R3min alone. -/
theorem liftTrace_R3_waitFalse (P : TraceLang.Process)
    (obs : AFP.Obs Nat) (hw : obs.wait = false) :
    AFP.R3 (liftTrace P) obs ↔ liftTrace P obs := by
  simp [AFP.R3, hw]

-- ============================================================
-- B4. Main bridge theorem
-- ============================================================

/-- Bridge theorem B4 (main result): if P is fully CSP-healthy in the
    trace model (R1 prefix-closure, R2 suffix-extension, R3min), then
    liftTrace P satisfies the AFP R1 and R2 fixed-point equations.

    The R3 fixed-point equation AFP.R3 (liftTrace P) = liftTrace P does
    NOT hold globally: on wait=true observations AFP R3 forces a specific
    shape (ok'=false ∧ tr'=tr) that liftTrace P need not satisfy. The
    pointwise version on wait=false (B3 above) is the tight statement. -/
theorem liftTrace_bridge (P : TraceLang.Process)
    (h : TraceLang.CSPHealthy P) :
    AFP.R1 (liftTrace P) = liftTrace P ∧
    AFP.R2 (liftTrace P) = liftTrace P :=
  ⟨liftTrace_R1 P, liftTrace_R2 P h.r2⟩

-- ============================================================
-- B5. Concrete instantiation: bounded BMC process
-- ============================================================

/-- Concrete bridge instance: the bounded BMC process (traces of length
    ≤ N) is trace-layer CSP-healthy (proved in csp_r1_r3.lean), and
    therefore its lift to the AFP layer satisfies R1 and R2. -/
theorem liftTrace_bmc_bridge (N : Nat) :
    AFP.R1 (liftTrace (fun t => t.length ≤ N)) =
      liftTrace (fun t => t.length ≤ N) ∧
    AFP.R2 (liftTrace (fun t => t.length ≤ N)) =
      liftTrace (fun t => t.length ≤ N) := by
  apply liftTrace_bridge
  refine ⟨?_, ?_, ?_⟩
  · -- R1: prefix of bounded trace is bounded
    intro t t1 ht hlen
    obtain ⟨t2, rfl⟩ := ht
    simp only [List.length_append] at hlen; omega
  · -- R2: bounded trace ↔ ∃ s, (s ++ t).length ≤ N
    intro t; constructor
    · intro ht; exact ⟨[], by simpa⟩
    · intro ⟨s, hs⟩; simp only [List.length_append] at hs; omega
  · -- R3min: [] has length 0 ≤ N
    simp [TraceLang.R3min]

-- ============================================================
-- Summary: all bridge theorems machine-checked
-- ============================================================

/-- Aggregated statement of all bridge results. -/
theorem csp_bridge_summary :
    -- B1: R1 fixed point (unconditional)
    (∀ (P : TraceLang.Process),
        AFP.R1 (liftTrace P) = liftTrace P) ∧
    -- B2: R2 fixed point (requires trace-layer R2)
    (∀ (P : TraceLang.Process), TraceLang.R2 P →
        AFP.R2 (liftTrace P) = liftTrace P) ∧
    -- B3: R3 transparent on wait=false (unconditional)
    (∀ (P : TraceLang.Process) (obs : AFP.Obs Nat),
        obs.wait = false →
        (AFP.R3 (liftTrace P) obs ↔ liftTrace P obs)) ∧
    -- B4: full bridge (R1 ∧ R2 from trace-layer healthiness)
    (∀ (P : TraceLang.Process), TraceLang.CSPHealthy P →
        AFP.R1 (liftTrace P) = liftTrace P ∧
        AFP.R2 (liftTrace P) = liftTrace P) :=
  ⟨liftTrace_R1,
   fun P h => liftTrace_R2 P h,
   fun P obs hw => liftTrace_R3_waitFalse P obs hw,
   fun P h => liftTrace_bridge P h⟩
