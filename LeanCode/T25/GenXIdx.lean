import T25.GenXArith

/-! # The number of a word by one multiplication -/

namespace T25.GenX
open T25.Gen T25.GenW CAP Finset

/-! ## The digits in lanes of 512 bits -/

/-- 8 times the digit of the degree with the code `z` -/
def dd (z : ℕ) : ℕ := Nat.land z 24 + Nat.land z 32 / 4
theorem dd_code : ∀ p, p = 0 ∨ 4 ≤ p ∧ p ≤ 7 → dd (Gen.code p) = 8 * (p - 3) := by
  intro p h
  obtain rfl | rfl | rfl | rfl | rfl : p = 0 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
  all_goals rfl
theorem dd_mod (z : ℕ) : dd z = dd (z % 256) := by
  unfold dd
  have e : ∀ m, m < 256 → Nat.land z m = Nat.land (z % 256) m := fun m hm => by
    rw [← land255]
    have : m = 255 &&& m := by rw [Nat.and_comm, show 255 = 2 ^ 8 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hm]
    show z &&& m = z &&& 255 &&& m
    rw [Nat.and_assoc, ← this]
  rw [e 24 (by norm_num), e 32 (by norm_num)]
theorem dd_le (z : ℕ) : dd z ≤ 32 := by
  unfold dd
  have h1 : Nat.land z 24 ≤ 24 := Nat.and_le_right
  have h2 : Nat.land z 32 ≤ 32 := Nat.and_le_right
  omega

theorem land_high (a b n : ℕ) : a &&& b * 2 ^ n = (a / 2 ^ n &&& b) * 2 ^ n := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, mul_comm b, mul_comm _ (2 ^ n), Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_and, Nat.testBit_div_two_pow]
  by_cases h : n ≤ i
  · simp [h]
  · simp [h]

theorem F24_eq : F24 = packSum 512 7 fun _ => 24 * 2 ^ 256 := by simp only [packSum, sum_range_succ, range_zero, sum_empty]; decide +kernel
theorem F32_eq : F32 = packSum 512 7 fun _ => 32 * 2 ^ 256 := by simp only [packSum, sum_range_succ, range_zero, sum_empty]; decide +kernel

theorem packSum_five (m : ℕ) (d : ℕ → ℕ) : packSum 512 m d ≡ ∑ k ∈ range m, d k * 5 ^ k [MOD M5] := by
  have five : 2 ^ 512 ≡ 5 [MOD M5] := by show 2 ^ 512 % M5 = 5 % M5; decide +kernel
  induction m with
  | zero => exact Nat.ModEq.refl _
  | succ m ih =>
    rw [show packSum 512 (m + 1) d = packSum 512 m d + d m * 2 ^ (512 * m) from sum_range_succ _ _, sum_range_succ, pow_mul]
    exact ih.add ((five.pow m).mul_left _)

theorem digs_eq (a : ℕ → ℕ) (ha : ∀ k < 7, a k < 2 ^ 512) :
    Nat.shiftRight (Nat.mod (digs (packSum 512 7 a)) M5) 256 = ∑ k ∈ range 7, dd (a k / 2 ^ 256) * 5 ^ k := by
  have e : digs (packSum 512 7 a) = packSum 512 7 fun k => 2 ^ 256 * dd (a k / 2 ^ 256) := by
    show (packSum 512 7 a &&& F24) + Nat.shiftRight (packSum 512 7 a &&& F32) 2 = _
    rw [F24_eq, F32_eq, packSum_and 512 7 _ _ ha (fun _ _ => by decide +kernel), packSum_and 512 7 _ _ ha (fun _ _ => by decide +kernel)]
    have e2 : (packSum 512 7 fun k => a k &&& 32 * 2 ^ 256) = 4 * packSum 512 7 fun k => 2 ^ 256 * (Nat.land (a k / 2 ^ 256) 32 / 4) := by
      rw [← packSum_mul]
      refine packSum_congr _ _ fun k _ => ?_
      rw [land_high]
      have : (a k / 2 ^ 256 &&& 32) = 4 * (Nat.land (a k / 2 ^ 256) 32 / 4) := by
        show Nat.land _ 32 = _
        have : ∀ z, Nat.land z 32 % 4 = 0 := fun z => by
          rw [show 4 = 2 ^ 2 by norm_num, ← Nat.and_two_pow_sub_one_eq_mod]
          show z &&& 32 &&& 3 = 0
          rw [Nat.and_assoc]; exact Nat.and_zero z
        have := this (a k / 2 ^ 256)
        omega
      rw [this]; ring
    rw [e2, show ∀ z, Nat.shiftRight (4 * z) 2 = z from fun z => by
      show (4 * z) >>> 2 = z
      rw [Nat.shiftRight_eq_div_pow]; omega, ← packSum_add]
    refine packSum_congr _ _ fun k _ => ?_
    rw [land_high]; unfold dd
    show (Nat.land _ 24) * _ + _ = _
    ring
  have lt : ∑ k ∈ range 7, 2 ^ 256 * dd (a k / 2 ^ 256) * 5 ^ k < M5 := by
    refine lt_of_le_of_lt (sum_le_sum fun k _ => Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (dd_le _))) ?_
    simp only [sum_range_succ, range_zero, sum_empty]
    decide +kernel
  have k := packSum_five 7 fun k => 2 ^ 256 * dd (a k / 2 ^ 256)
  have k : packSum 512 7 (fun k => 2 ^ 256 * dd (a k / 2 ^ 256)) % M5 = _ := k
  rw [e]
  show (packSum 512 7 _ % M5) >>> 256 = _
  rw [k, Nat.mod_eq_of_lt lt, Nat.shiftRight_eq_div_pow]
  rw [show ∑ k ∈ range 7, 2 ^ 256 * dd (a k / 2 ^ 256) * 5 ^ k = 2 ^ 256 * ∑ k ∈ range 7, dd (a k / 2 ^ 256) * 5 ^ k by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring]
  exact Nat.mul_div_cancel_left _ (by positivity)

/-! ## The factor of a star -/

/-- The first letter is in the highest lane. -/
def crP (h : ℕ) (x : ℕ → ℕ) : ℕ := ∑ j ∈ range h, 2 ^ (512 * (h - 1 - j) + (256 - 8 * x j))

theorem crP_eq {h L : ℕ} {x : ℕ → ℕ} (h4 : 4 ≤ h) (h7 : h ≤ 7) :
    L * crP h x = packSum 512 7 fun k => if k < h then L * 2 ^ (256 - 8 * x (h - 1 - k)) else 0 := by
  interval_cases h <;> simp only [crP, packSum, sum_range_succ, range_zero, sum_empty, pow_add] <;> norm_num <;> ring

theorem idx_eq {h L : ℕ} {x p : ℕ → ℕ} (h4 : 4 ≤ h) (h7 : h ≤ 7) (hL : L < 2 ^ 256) (hx : ∀ j < h, x j < 32)
    (hp : ∀ j < h, byt L (x j) = Gen.code (p j)) (p7 : ∀ j < h, p j = 0 ∨ 4 ≤ p j ∧ p j ≤ 7) :
    Nat.shiftRight (Nat.mod (digs (Nat.mul L (crP h x))) M5) 256 = 8 * wnum ((List.range h).map p) := by
  rw [show Nat.mul L (crP h x) = L * crP h x from rfl, crP_eq h4 h7, digs_eq]
  · have one : ∀ j < h, dd (L * 2 ^ (256 - 8 * x j) / 2 ^ 256) = 8 * (p j - 3) := fun j hj => by
      have := hx j hj
      rw [show L * 2 ^ (256 - 8 * x j) / 2 ^ 256 = L / 256 ^ x j by
        rw [← pow8, show (2 : ℕ) ^ 256 = 2 ^ (8 * x j) * 2 ^ (256 - 8 * x j) by rw [← pow_add]; congr 1; omega]
        exact Nat.mul_div_mul_right _ _ (by positivity), dd_mod, show L / 256 ^ x j % 256 = byt L (x j) from rfl, hp j hj, dd_code _ (p7 j hj)]
    have z : dd (0 / 2 ^ 256) = 0 := by rw [Nat.zero_div]; rfl
    have val : ∀ k, dd ((if k < h then L * 2 ^ (256 - 8 * x (h - 1 - k)) else 0) / 2 ^ 256) = if k < h then 8 * (p (h - 1 - k) - 3) else 0 := fun k => by
      split_ifs with q
      · exact one _ (by omega)
      · exact z
    simp only [val]
    interval_cases h <;> simp only [sum_range_succ, range_zero, sum_empty, List.range_succ, List.range_zero, List.map_append, List.map_nil,
        List.map_cons, List.nil_append, List.cons_append, wnum_cons, List.length_cons, List.length_nil] <;> norm_num [wnum] <;> ring
  · intro k _
    show (if _ then _ else _) < _
    split_ifs
    · calc _ < 2 ^ 256 * 2 ^ (256 - 8 * x (h - 1 - k)) := Nat.mul_lt_mul_of_pos_right hL (by positivity)
        _ ≤ 2 ^ 256 * 2 ^ 256 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ = 2 ^ 512 := by rw [← pow_add]
    · positivity
end T25.GenX
