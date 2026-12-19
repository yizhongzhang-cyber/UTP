-- Refinement Chain Termination in Finite State Spaces (refine-loop support)
-- ==========================================================================
-- Zero sorry. Lean 4.37.1 core only (no Mathlib).
-- ==========================================================================

set_option linter.unusedVariables false

-- ---------------------------------------------------------------------------
-- 1. Design model
-- ---------------------------------------------------------------------------

structure Design (n : Nat) where
  pre  : Nat → Bool
  post : Nat → Nat → Bool

-- ---------------------------------------------------------------------------
-- 2. Refinement relations
-- ---------------------------------------------------------------------------

def DesignRefines {n : Nat} (d1 d2 : Design n) : Prop :=
  (∀ i, i < n → d1.pre i = true → d2.pre i = true) ∧
  (∀ i j, i < n → j < n → d2.post i j = true → d1.post i j = true)

def StrictRefines {n : Nat} (d1 d2 : Design n) : Prop :=
  DesignRefines d1 d2 ∧ ¬ DesignRefines d2 d1

-- ---------------------------------------------------------------------------
-- 3. Counting machinery
-- ---------------------------------------------------------------------------

def cntPre (p : Nat → Bool) : Nat → Nat
  | 0     => 0
  | m + 1 => cntPre p m + (if p m then 1 else 0)

def cntRows (post : Nat → Nat → Bool) (cols : Nat) : Nat → Nat
  | 0     => 0
  | r + 1 => cntRows post cols r + cntPre (post r) cols

def preCount  {n : Nat} (d : Design n) : Nat := cntPre  d.pre n
def postCount {n : Nat} (d : Design n) : Nat := cntRows d.post n n

def designMeasure {n : Nat} (d : Design n) : Nat :=
  preCount d + (n * n - postCount d)

-- ---------------------------------------------------------------------------
-- 4. cntPre lemmas
-- ---------------------------------------------------------------------------

theorem cntPre_le (p : Nat → Bool) : ∀ m, cntPre p m ≤ m := by
  intro m; induction m with
  | zero => simp [cntPre]
  | succ k ih => simp only [cntPre]; split <;> omega

theorem cntPre_mono {p q : Nat → Bool} :
    ∀ m, (∀ k, k < m → p k = true → q k = true) → cntPre p m ≤ cntPre q m := by
  intro m h; induction m with
  | zero => simp [cntPre]
  | succ k ih =>
    simp only [cntPre]
    have hih := ih (fun j hj => h j (by omega))
    have hrow : (if p k then 1 else 0) ≤ (if q k then 1 else 0) := by
      split
      · next hp => have := h k (by omega) hp; simp [this]
      · omega
    omega

theorem cntPre_strict (p q : Nat → Bool) (m i : Nat)
    (hmon : ∀ k, k < m → p k = true → q k = true)
    (hi : i < m) (hpi : p i = false) (hqi : q i = true) :
    cntPre p m < cntPre q m := by
  induction m with
  | zero => omega
  | succ k ih =>
    simp only [cntPre]
    have hrow : (if p k then 1 else 0) ≤ (if q k then 1 else 0) := by
      split
      · next hp => have := hmon k (by omega) hp; simp [this]
      · omega
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
    · have hih := ih (fun j hj => hmon j (by omega)) hlt; omega
    · have hbase := cntPre_mono k (fun j hj => hmon j (by omega))
      have hpk : p k = false := heq ▸ hpi
      have hqk : q k = true  := heq ▸ hqi
      simp [hpk, hqk]; omega

-- ---------------------------------------------------------------------------
-- 5. cntRows lemmas
-- ---------------------------------------------------------------------------

theorem cntRows_le (post : Nat → Nat → Bool) (cols : Nat) :
    ∀ r, cntRows post cols r ≤ r * cols := by
  intro r; induction r with
  | zero => simp [cntRows]
  | succ k ih =>
    simp only [cntRows]
    have hrow := cntPre_le (post k) cols
    have hmul : (k + 1) * cols = k * cols + cols := Nat.succ_mul k cols
    omega

theorem cntRows_mono {P Q : Nat → Nat → Bool} (cols : Nat) :
    ∀ r, (∀ a b, a < r → b < cols → Q a b = true → P a b = true) →
      cntRows Q cols r ≤ cntRows P cols r := by
  intro r h; induction r with
  | zero => simp [cntRows]
  | succ k ih =>
    simp only [cntRows]
    have hih  := ih (fun a b ha hb => h a b (by omega) hb)
    have hrow := cntPre_mono cols (fun b hb => h k b (by omega) hb)
    omega

theorem cntRows_strict (P Q : Nat → Nat → Bool) (cols r i : Nat)
    (hmon : ∀ a b, a < r → b < cols → Q a b = true → P a b = true)
    (hi : i < r)
    (hrow_lt : cntPre (Q i) cols < cntPre (P i) cols) :
    cntRows Q cols r < cntRows P cols r := by
  induction r with
  | zero => omega
  | succ k ih =>
    simp only [cntRows]
    have hrowk : cntPre (Q k) cols ≤ cntPre (P k) cols :=
      cntPre_mono cols (fun b hb => hmon k b (by omega) hb)
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
    · have hbase := cntRows_mono cols k (fun a b ha hb => hmon a b (by omega) hb)
      have hih   := ih (fun a b ha hb => hmon a b (by omega) hb) hlt; omega
    · have hbase := cntRows_mono cols k (fun a b ha hb => hmon a b (by omega) hb)
      have hlt2 : cntPre (Q k) cols < cntPre (P k) cols := heq ▸ hrow_lt
      omega

-- ---------------------------------------------------------------------------
-- 6. Helpers
-- ---------------------------------------------------------------------------

theorem bool_false_of_ne {b : Bool} (h : b ≠ true) : b = false := by
  cases b <;> simp_all

theorem cntPre_equal_then_converse (p q : Nat → Bool) (m : Nat)
    (hle : ∀ k, k < m → p k = true → q k = true)
    (heq : cntPre p m = cntPre q m) :
    ∀ k, k < m → q k = true → p k = true := by
  intro k hk hqk
  rcases Bool.eq_false_or_eq_true (p k) with hp | hp
  · -- p k = true: done
    exact hp
  · -- p k = false: strict increase → contradicts heq
    have hlt := cntPre_strict p q m k hle hk hp hqk; omega

theorem cntRows_equal_then_converse (P Q : Nat → Nat → Bool) (cols r : Nat)
    (hle : ∀ a b, a < r → b < cols → Q a b = true → P a b = true)
    (heq : cntRows Q cols r = cntRows P cols r) :
    ∀ a b, a < r → b < cols → P a b = true → Q a b = true := by
  intro a b ha hb hPab
  rcases Bool.eq_false_or_eq_true (Q a b) with hq | hq
  · -- Q a b = true: done
    exact hq
  · -- Q a b = false: strict increase → contradicts heq
    have hrow_lt := cntPre_strict (Q a) (P a) cols b (fun c hc => hle a c ha hc) hb hq hPab
    have hlt := cntRows_strict P Q cols r a hle ha hrow_lt; omega

-- ---------------------------------------------------------------------------
-- 7. Measure monotonicity
-- ---------------------------------------------------------------------------

theorem refines_measure_mono {n : Nat} {d1 d2 : Design n}
    (h : DesignRefines d1 d2) : designMeasure d1 ≤ designMeasure d2 := by
  simp only [designMeasure, preCount, postCount]
  have hpre  := cntPre_mono  n h.1
  have hpost := cntRows_mono n n h.2
  have hb1   := cntRows_le d1.post n n
  have hb2   := cntRows_le d2.post n n
  omega

-- ---------------------------------------------------------------------------
-- 8. Strict refinement strictly increases the measure
-- ---------------------------------------------------------------------------

theorem design_measure_strict {n : Nat} {d1 d2 : Design n}
    (h : StrictRefines d1 d2) : designMeasure d1 < designMeasure d2 := by
  obtain ⟨href, hne⟩ := h
  apply Nat.lt_of_le_of_ne (refines_measure_mono href)
  intro heq
  apply hne
  simp only [designMeasure, preCount, postCount] at heq
  have hpre  := cntPre_mono  n href.1
  have hpost := cntRows_mono n n href.2
  have hb1   := cntRows_le d1.post n n
  have hb2   := cntRows_le d2.post n n
  have hA : cntPre d1.pre n = cntPre d2.pre n := by omega
  have hB : cntRows d2.post n n = cntRows d1.post n n := by omega
  constructor
  · exact cntPre_equal_then_converse d1.pre d2.pre n href.1 hA
  · exact cntRows_equal_then_converse d1.post d2.post n n href.2 hB

-- ---------------------------------------------------------------------------
-- 9. Acyclicity
-- ---------------------------------------------------------------------------

theorem strict_refines_irrefl {n : Nat} (d : Design n) :
    ¬ StrictRefines d d := by
  intro ⟨_, hne⟩
  exact hne ⟨fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem strict_refines_asymm {n : Nat} {d1 d2 : Design n}
    (h12 : StrictRefines d1 d2) : ¬ StrictRefines d2 d1 := by
  intro h21
  have ha := design_measure_strict h12
  have hb := design_measure_strict h21
  omega

theorem no_strict_cycle {n : Nat} {d1 d2 : Design n}
    (h12 : StrictRefines d1 d2) (h21 : StrictRefines d2 d1) : False :=
  strict_refines_asymm h12 h21

-- ---------------------------------------------------------------------------
-- 10. Chain bound
-- ---------------------------------------------------------------------------

theorem measure_upper {n : Nat} (d : Design n) : designMeasure d ≤ n + n * n := by
  simp only [designMeasure, preCount, postCount]
  have := cntPre_le d.pre n
  have := cntRows_le d.post n n
  omega

theorem tele (g : Nat → Nat) (k : Nat)
    (hstep : ∀ i, i < k → g i < g (i + 1)) : g 0 + k ≤ g k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm := ih (fun i hi => hstep i (by omega))
    have hs := hstep m (by omega)
    omega

theorem chain_length_bounded (n k : Nat) (m : Nat → Design n)
    (hstep : ∀ i, StrictRefines (m i) (m (i + 1))) : k ≤ n + n * n := by
  have htele := tele (fun i => designMeasure (m i)) k
    (fun i _ => design_measure_strict (hstep i))
  have hub := measure_upper (m k)
  omega

theorem loop_terminates (n k : Nat) (m : Nat → Design n)
    (hstep : ∀ i, StrictRefines (m i) (m (i + 1))) : k ≤ n + n * n :=
  chain_length_bounded n k m hstep

theorem no_infinite_chain (n : Nat) :
    ¬ ∃ m : Nat → Design n, ∀ i, StrictRefines (m i) (m (i + 1)) := by
  intro ⟨m, hstep⟩
  have hb := chain_length_bounded n (n + n * n + 1) m hstep
  omega

-- ---------------------------------------------------------------------------
-- 11. Summary
-- ---------------------------------------------------------------------------

theorem refinement_chain_summary (n : Nat) :
    (∀ d : Design n, DesignRefines d d) ∧
    (∀ d1 d2 d3 : Design n,
        DesignRefines d1 d2 → DesignRefines d2 d3 → DesignRefines d1 d3) ∧
    (∀ d1 d2 : Design n, StrictRefines d1 d2 →
        designMeasure d1 < designMeasure d2) ∧
    (∀ d : Design n, ¬ StrictRefines d d) ∧
    (∀ d1 d2 : Design n, StrictRefines d1 d2 → ¬ StrictRefines d2 d1) ∧
    (∀ (k : Nat) (m : Nat → Design n),
        (∀ i, StrictRefines (m i) (m (i + 1))) → k ≤ n + n * n) ∧
    (¬ ∃ m : Nat → Design n, ∀ i, StrictRefines (m i) (m (i + 1))) :=
  ⟨fun d => ⟨fun _ _ h => h, fun _ _ _ _ h => h⟩,
   fun d1 d2 d3 h12 h23 =>
     ⟨fun i hi h1 => h23.1 i hi (h12.1 i hi h1),
      fun i j hi hj h3 => h12.2 i j hi hj (h23.2 i j hi hj h3)⟩,
   fun d1 d2 h => design_measure_strict h,
   fun d => strict_refines_irrefl d,
   fun d1 d2 h12 => strict_refines_asymm h12,
   fun k m hstep => chain_length_bounded n k m hstep,
   no_infinite_chain n⟩
