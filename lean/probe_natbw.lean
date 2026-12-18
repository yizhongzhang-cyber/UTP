-- Probe: which Nat bitwise names are available in Lean 4.36.0 core?
-- Check land / lor / xor / shiftLeft / shiftRight vs &&& / ||| / ^^^ / <<< / >>>
set_option linter.unusedVariables false

-- 1. Nat.land
#check @Nat.land           -- expect: Nat → Nat → Nat

-- 2. Nat.lor
#check @Nat.lor

-- 3. Nat.xor
#check @Nat.xor

-- 4. Nat.shiftLeft
#check @Nat.shiftLeft

-- 5. Nat.shiftRight
#check @Nat.shiftRight

-- 6. Int.toNat / Int.ofNat round-trip in context
example (a b : Int) (ha : a ≥ 0) (hb : b ≥ 0) :
    (Int.ofNat (Nat.land (Int.toNat a) (Int.toNat b))) ≥ 0 := by
  simp [Int.ofNat_nonneg]

-- 7. Int.toNat / Int.ofNat with Nat.lor
example (a b : Int) (ha : a ≥ 0) (hb : b ≥ 0) :
    (Int.ofNat (Nat.lor (Int.toNat a) (Int.toNat b))) ≥ 0 := by
  simp [Int.ofNat_nonneg]

-- 8. Int.toNat / Int.ofNat with Nat.xor
example (a b : Int) (ha : a ≥ 0) (hb : b ≥ 0) :
    (Int.ofNat (Nat.xor (Int.toNat a) (Int.toNat b))) ≥ 0 := by
  simp [Int.ofNat_nonneg]
