-- CSP Healthiness Conditions R1, R2, R3 — Trace Model with Parallel Composition
-- ================================================================================
-- Reference: Hoare & He Jifeng, "Unifying Theories of Programming" (1998),
--            Chapter 8; Foster, Zeyda & Woodcock, AFP entry "UTP" (Isabelle).
--
-- Model: a process is a predicate on finite lists of step indices (traces).
-- This is the trace-language model that directly corresponds to the tool's
-- ConcurrentSystem IR (bounded interleaving of state machines).
--
-- Claims formalised (Lean 4.36.0 core, no Mathlib):
--
--   C1. R1 (prefix closure, append form), R2 (suffix extension), R3min
--       (empty trace) defined and shown to hold for the tool's bounded BMC
--       process (length ≤ N).
--
--   C2. Parallel composition (shuffle product / interleaving) is closed under
--       ALL THREE conditions R1, R2 and R3min — machine-checked, no sorry.
--       Both R1 and R2 closure rest on a single split lemma for
--       interleavings (interleaving_split), also machine-checked.
--
--   C3. R2 reachability gap: the "nonempty trace" process (image of
--       initial-state-anchored reachability) is NOT R2-healthy — backward
--       extension escapes the anchored set (machine-checked countermodel).
--
--   C4. BMC completeness within bound (first-order identity, machine-checked).
-- ================================================================================

set_option linter.unusedVariables false

-- ---------------------------------------------------------------------------
-- 1. Trace model
-- ---------------------------------------------------------------------------

abbrev Trace := List Nat
abbrev Process := Trace → Prop

-- ---------------------------------------------------------------------------
-- 2. R1 — Prefix closure (append form: t1 is a prefix of t iff
--      t = t1 ++ t2 for some t2; equivalent to the take-based form)
-- ---------------------------------------------------------------------------

def R1 (P : Process) : Prop :=
  ∀ (t t1 : Trace), (∃ t2, t = t1 ++ t2) → P t → P t1

theorem R1_universal : R1 (fun _ => True) := fun _ _ _ _ => trivial

theorem R1_empty : R1 (fun _ => False) := fun _ _ _ h => h

theorem R1_length_bounded (N : Nat) : R1 (fun t => t.length ≤ N) := by
  intro t t1 ht hlen
  obtain ⟨t2, rfl⟩ := ht
  simp only [List.length_append] at hlen
  omega

theorem R1_single_trace_not_healthy : ¬ R1 (fun t => t = [0, 1, 0]) := by
  intro h
  have hp : (fun t => t = [0, 1, 0]) [0, 1, 0] := rfl
  have hw : ([0, 1, 0] : Trace) = [0, 1] ++ [0] := rfl
  have hx := h [0, 1, 0] [0, 1] ⟨[0], hw⟩ hp
  simp at hx

-- ---------------------------------------------------------------------------
-- 3. R2 — Trace extension
-- ---------------------------------------------------------------------------

def R2img (P : Process) : Process := fun t => ∃ s, P (s ++ t)

def R2 (P : Process) : Prop := ∀ t, P t ↔ R2img P t

theorem R2_universal : R2 (fun _ => True) := fun t =>
  ⟨fun _ => ⟨[], trivial⟩, fun _ => trivial⟩

theorem R2_length_bounded (N : Nat) : R2 (fun t => t.length ≤ N) := by
  intro t; constructor
  · intro ht; exact ⟨[], by simpa⟩
  · intro ⟨s, hs⟩
    simp only [List.length_append] at hs; omega

theorem R2img_mono {P Q : Process} (h : ∀ t, P t → Q t) :
    ∀ t, R2img P t → R2img Q t :=
  fun t ⟨s, hs⟩ => ⟨s, h _ hs⟩

-- ---------------------------------------------------------------------------
-- 4. R3min — Initial stability
-- ---------------------------------------------------------------------------

def R3min (P : Process) : Prop := P []

theorem R3_universal : R3min (fun _ => True) := trivial

theorem R3_length_bounded (N : Nat) : R3min (fun t => t.length ≤ N) := by
  simp [R3min]

-- ---------------------------------------------------------------------------
-- 5. Full CSP healthiness
-- ---------------------------------------------------------------------------

structure CSPHealthy (P : Process) : Prop where
  r1 : R1 P
  r2 : R2 P
  r3 : R3min P

theorem CSP_universal : CSPHealthy (fun _ => True) :=
  ⟨R1_universal, R2_universal, R3_universal⟩

theorem CSP_length_bounded (N : Nat) : CSPHealthy (fun t => t.length ≤ N) :=
  ⟨R1_length_bounded N, R2_length_bounded N, R3_length_bounded N⟩

-- ---------------------------------------------------------------------------
-- 6. Parallel composition (shuffle / interleaving)
-- ---------------------------------------------------------------------------

/-- t is a valid interleaving of p and q. -/
inductive isInterleaving : Trace → Trace → Trace → Prop
  | nil   : isInterleaving [] [] []
  | left  {a p q t} : isInterleaving p q t → isInterleaving (a :: p) q (a :: t)
  | right {a p q t} : isInterleaving p q t → isInterleaving p (a :: q) (a :: t)

/-- Shuffle product of two processes. -/
def shuffle (P Q : Process) : Process :=
  fun t => ∃ p q, P p ∧ Q q ∧ isInterleaving p q t

/-- SPLIT LEMMA (core of both R1 and R2 closure): if w = x ++ y is an
    interleaving of p and q, then p and q each split into a part that
    interleaves x and a part that interleaves y. -/
theorem interleaving_split : ∀ {p q w : Trace},
    isInterleaving p q w → ∀ (x y : Trace), w = x ++ y →
    ∃ p1 p2 q1 q2, p = p1 ++ p2 ∧ q = q1 ++ q2 ∧
      isInterleaving p1 q1 x ∧ isInterleaving p2 q2 y := by
  intro p q w h
  induction h with
  | nil =>
    intro x y hw
    cases x with
    | nil =>
      cases y with
      | nil =>
        exact ⟨[], [], [], [], rfl, rfl, isInterleaving.nil, isInterleaving.nil⟩
      | cons b l => simp at hw
    | cons a l => simp at hw
  | @left a p q t hp ih =>
    intro x y hw
    cases x with
    | nil =>
      simp only [List.nil_append] at hw
      subst hw
      exact ⟨[], a :: p, [], q, rfl, rfl, isInterleaving.nil,
             isInterleaving.left hp⟩
    | cons a' xs =>
      rw [List.cons_append] at hw
      injection hw with hae hrest
      subst hae
      obtain ⟨p1, p2, q1, q2, hpq, hqq, hu, hv⟩ := ih xs y hrest
      exact ⟨a :: p1, p2, q1, q2, by simp [hpq], hqq,
             isInterleaving.left hu, hv⟩
  | @right a p q t hp ih =>
    intro x y hw
    cases x with
    | nil =>
      simp only [List.nil_append] at hw
      subst hw
      exact ⟨[], p, [], a :: q, rfl, rfl, isInterleaving.nil,
             isInterleaving.right hp⟩
    | cons a' xs =>
      rw [List.cons_append] at hw
      injection hw with hae hrest
      subst hae
      obtain ⟨p1, p2, q1, q2, hpq, hqq, hu, hv⟩ := ih xs y hrest
      exact ⟨p1, p2, a :: q1, q2, hpq, by simp [hqq],
             isInterleaving.right hu, hv⟩

/-- R1 is closed under shuffle: a prefix of an interleaving is an
    interleaving of prefixes, obtained from the split lemma at the
    append point. -/
theorem shuffle_R1 {P Q : Process} (hP : R1 P) (hQ : R1 Q) : R1 (shuffle P Q) := by
  intro t t1 hpre hshuf
  obtain ⟨t2, ht⟩ := hpre
  obtain ⟨p, q, hp, hq, hil⟩ := hshuf
  subst ht
  obtain ⟨p1, p2, q1, q2, rfl, rfl, hu, hv⟩ :=
    interleaving_split hil t1 t2 rfl
  have e1 : ∃ z, p1 ++ p2 = p1 ++ z := ⟨p2, rfl⟩
  have e2 : ∃ z, q1 ++ q2 = q1 ++ z := ⟨q2, rfl⟩
  exact ⟨p1, q1, hP _ _ e1 hp, hQ _ _ e2 hq, hu⟩

/-- R3min is closed under shuffle (empty interleaves to empty). -/
theorem shuffle_R3 {P Q : Process} (hP : R3min P) (hQ : R3min Q) :
    R3min (shuffle P Q) :=
  ⟨[], [], hP, hQ, isInterleaving.nil⟩

/-- R2 is closed under shuffle (uses the split lemma).
    Forward direction: shuffle-membership of t embeds into the R2 image
    with extension s = [].  Backward direction: an interleaving of p and q
    over s ++ t splits into an s-part and a t-part; the R2 healthiness of
    P and Q re-anchors the t-parts p2 ∈ P, q2 ∈ Q, and the t-part
    interleaving witnesses shuffle-membership of t. -/
theorem shuffle_R2 {P Q : Process} (hP : R2 P) (hQ : R2 Q) :
    R2 (shuffle P Q) := by
  intro t
  constructor
  · intro ⟨p, q, hp, hq, hil⟩
    exact ⟨[], p, q, hp, hq, hil⟩
  · intro ⟨s, p, q, hp, hq, hil⟩
    obtain ⟨p1, p2, q1, q2, rfl, rfl, _, hil2⟩ :=
      interleaving_split hil s t rfl
    exact ⟨p2, q2, (hP p2).mpr ⟨p1, hp⟩, (hQ q2).mpr ⟨q1, hq⟩, hil2⟩

/-- Parallel composition preserves full CSP healthiness: R1, R2 and R3min
    are all closed under the shuffle/interleaving product
    (machine-checked, no sorry). -/
theorem CSP_shuffle {P Q : Process} (hP : CSPHealthy P) (hQ : CSPHealthy Q) :
    CSPHealthy (shuffle P Q) :=
  ⟨shuffle_R1 hP.r1 hQ.r1,
   shuffle_R2 hP.r2 hQ.r2,
   shuffle_R3 hP.r3 hQ.r3⟩

-- ---------------------------------------------------------------------------
-- 7. R2 reachability gap and BMC completeness
-- ---------------------------------------------------------------------------

theorem R2_nonempty_traces_not_healthy : ¬ R2 (fun t => t ≠ []) := by
  intro h
  have hx : (fun t => t ≠ []) [] := (h []).mpr ⟨[0], by simp⟩
  exact hx rfl

theorem bmc_completeness_within_bound (f : Nat → Bool) (N : Nat)
    (hsafe : ∀ k, 1 ≤ k → k ≤ N → f k = true) :
    ¬ ∃ k, 1 ≤ k ∧ k ≤ N ∧ f k = false := by
  intro ⟨k, hk1, hkN, hfail⟩
  have := hsafe k hk1 hkN; simp [this] at hfail

theorem bmc_violation_blocks_safe (f : Nat → Bool) (N : Nat)
    (hviol : ∃ n, 1 ≤ n ∧ n ≤ N ∧ f n = false) :
    ¬ ∀ k, 1 ≤ k → k ≤ N → f k = true := by
  intro hall
  obtain ⟨n, hn1, hnN, hfail⟩ := hviol
  have := hall n hn1 hnN; simp [this] at hfail

/-- Full boundary statement:
    (1) the bounded BMC process is fully CSP-healthy;
    (2) the per-depth report is exhaustive within the bound;
    (3) the nonempty-trace (reachability) process is NOT R2-healthy. -/
theorem tool_soundness_boundary :
    CSPHealthy (fun t => t.length ≤ 12)
    ∧ (∀ (f : Nat → Bool) (N : Nat),
        (∀ k, 1 ≤ k → k ≤ N → f k = true) →
        ¬ ∃ k, 1 ≤ k ∧ k ≤ N ∧ f k = false)
    ∧ ¬ R2 (fun t => t ≠ []) :=
  ⟨CSP_length_bounded 12,
   fun f N => bmc_completeness_within_bound f N,
   R2_nonempty_traces_not_healthy⟩
