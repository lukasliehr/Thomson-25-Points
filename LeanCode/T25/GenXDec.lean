import T25.GenWRun
import T25.GenXMask

/-! # What the test of a bank says about a state -/

namespace T25.GenX
open T25.Gen T25.GenW CAP Finset

theorem SIX_byt : ∀ b < 32, byt SIX b = if b = 0 then 7 else 6 := by decide +kernel
theorem Y31_byt : ∀ b < 32, byt Y31 b = 248 := by decide +kernel
theorem low_byt : ∀ b < 32, byt low b = 255 := by decide +kernel
theorem low_lt : low < 256 ^ 32 := by decide +kernel
theorem Y31_lt : Y31 < 256 ^ 32 := by decide +kernel
theorem p64 : (2 : ℕ) ^ 512 = 256 ^ 64 := by decide +kernel

/-- the counters -/
def STv (st : ℕ) : ℕ := 255 * (1 - st % 2) * 256 ^ 0 + 255 * (1 - st / 2) * 256 ^ 31
theorem STs_eq (st : ℕ) : STs st = STv st := by
  unfold STs STv
  rw [show Nat.land st 1 = st % 2 from Nat.and_two_pow_sub_one_eq_mod st 1]
  show 255 * ((1 - st % 2) + Nat.shiftLeft (1 - st >>> 1) (8 * 31)) = _
  rw [shl, Nat.shiftRight_eq_div_pow]; ring
theorem STv_lt (st : ℕ) : STv st ≤ 255 + 255 * 256 ^ 31 := by
  unfold STv
  have h1 : 255 * (1 - st % 2) * 256 ^ 0 ≤ 255 := by rw [pow_zero]; omega
  have h2 : 255 * (1 - st / 2) * 256 ^ 31 ≤ 255 * 256 ^ 31 := Nat.mul_le_mul_right _ (by omega)
  exact Nat.add_le_add h1 h2
theorem STv_byt (st j : ℕ) : byt (STv st) j = (if j = 0 then 255 * (1 - st % 2) else 0) + if j = 31 then 255 * (1 - st / 2) else 0 := by
  have z : ∀ j, byt 0 j = 0 := fun j => by unfold byt; simp
  have h1 := byt_add (w := 0) (z := 255 * (1 - st % 2)) (k := 0) (by rw [z]; omega)
  have h2 := byt_add (w := 0 + 255 * (1 - st % 2) * 256 ^ 0) (z := 255 * (1 - st / 2)) (k := 31) (by rw [h1, z, if_neg (by norm_num)]; omega)
  have := h2 j
  rw [h1, z, zero_add, zero_add] at this
  exact this

section
variable {i l r six st w : ℕ}

def Mv (i st : ℕ) : ℕ := (255 + 255 * 256 ^ 896) * 256 ^ i + (low * 256 ^ (32 * i) + STv st)
def Nv (i l r six st : ℕ) : ℕ := l * 256 ^ i + (r * 256 ^ (32 * i) + (STv st + six * 256 ^ 1024))

theorem p_le {a b : ℕ} (h : a ≤ b) : 256 ^ a ≤ 256 ^ b := Nat.pow_le_pow_right (by norm_num) h
/-- label and counters -/
theorem head_lt (hi : i ≤ 31) (hl : l ≤ 255) : l * 256 ^ i + STv st < 256 ^ 33 := by
  have h1 := STv_lt st
  have h2 : l * 256 ^ i ≤ 255 * 256 ^ 31 := Nat.mul_le_mul hl (p_le hi)
  calc _ ≤ 255 * 256 ^ 31 + (255 + 255 * 256 ^ 31) := Nat.add_le_add h2 h1
    _ < _ := by norm_num
theorem head_lt' (hi : i ≤ 30) (hl : l ≤ 255) : l * 256 ^ i + STv st < 256 ^ 32 := by
  have h1 := STv_lt st
  have h2 : l * 256 ^ i ≤ 255 * 256 ^ 30 := Nat.mul_le_mul hl (p_le hi)
  calc _ ≤ 255 * 256 ^ 30 + (255 + 255 * 256 ^ 31) := Nat.add_le_add h2 h1
    _ < _ := by norm_num
theorem head_row (hi : i ≤ 27) (hl : l ≤ 255) (hr : r < 256 ^ 32) : l * 256 ^ i + STv st + r * 256 ^ (32 * i) < 256 ^ (896 + i) := by
  have h1 := head_lt (st := st) (i := i) (by omega) hl
  have h2 : r * 256 ^ (32 * i) ≤ 256 ^ (895 + i) := by
    calc _ ≤ 256 ^ 32 * 256 ^ (32 * i) := Nat.mul_le_mul_right _ hr.le
      _ = 256 ^ (32 + 32 * i) := (pow_add _ _ _).symm
      _ ≤ _ := p_le (by omega)
  have h3 : 256 ^ 33 ≤ 256 ^ (895 + i) := p_le (by omega)
  have h4 : 256 ^ (896 + i) = 256 * 256 ^ (895 + i) := by rw [← pow_succ']; congr 1; omega
  have h5 : 0 < 256 ^ (895 + i) := by positivity
  omega

/-- the byte of the mark -/
theorem mark_M (hi : i ≤ 27 ∨ 29 ≤ i) (h31 : i ≤ 31) : byt (Mv i st) (896 + i) = 255 := by
  rcases hi with hi | hi
  · have e : Mv i st = (255 * 256 ^ i + STv st + low * 256 ^ (32 * i)) + 256 ^ (896 + i) * 255 := by unfold Mv; rw [pow_add]; ring
    rw [e]
    have := byt_hi (B := 255) (head_row (st := st) hi le_rfl low_lt) 0
    rw [add_zero] at this; rw [this]; exact byt_id (by norm_num)
  · have e : Mv i st = (255 * 256 ^ i + STv st) + 256 ^ (896 + i) * (255 + 256 ^ (31 * i - 896) * low) := by
      unfold Mv; rw [show 32 * i = 896 + i + (31 * i - 896) by omega, pow_add, pow_add]; ring
    rw [e]
    have := byt_hi (B := 255 + 256 ^ (31 * i - 896) * low) ((head_lt (st := st) h31 (le_refl 255)).trans_le (p_le (show 33 ≤ 896 + i by omega))) 0
    rw [add_zero] at this; rw [this, byt_lo (by omega)]; exact byt_id (by norm_num)
theorem mark_N (hi : i ≤ 27 ∨ 29 ≤ i) (h31 : i ≤ 31) (hl : l ≤ 255) (hr : r < 256 ^ 32) : byt (Nv i l r six st) (896 + i) = 0 := by
  rcases hi with hi | hi
  · have e : Nv i l r six st = (l * 256 ^ i + STv st + r * 256 ^ (32 * i)) + 256 ^ 1024 * six := by unfold Nv; ring
    rw [e, byt_lo (by omega)]; exact byt_small (head_row hi hl hr) le_rfl
  · have e : Nv i l r six st = (l * 256 ^ i + STv st) + 256 ^ (32 * i) * (r + 256 ^ (1024 - 32 * i) * six) := by
      unfold Nv; rw [show (256 : ℕ) ^ 1024 = 256 ^ (32 * i) * 256 ^ (1024 - 32 * i) by rw [← pow_add]; congr 1; omega]; ring
    rw [e, byt_lo (by omega)]; exact byt_small (head_lt h31 hl) (by omega)

/-- the bytes of label and counters -/
theorem head_byt (h1 : 1 ≤ i) (h30 : i ≤ 30) (hl : l ≤ 255) (j : ℕ) (hj : j < 32) (X : ℕ) :
    byt (l * 256 ^ i + STv st + 256 ^ 32 * X) j = (if j = 0 then 255 * (1 - st % 2) else 0) + (if j = 31 then 255 * (1 - st / 2) else 0) + if j = i then l else 0 := by
  rw [byt_lo hj, add_comm (l * _), byt_add (by rw [STv_byt, if_neg (by omega), if_neg (by omega)]; omega), STv_byt]
theorem Nv_head (h1 : 1 ≤ i) : Nv i l r six st = l * 256 ^ i + STv st + 256 ^ 32 * (256 ^ (32 * (i - 1)) * r + 256 ^ 992 * six) := by
  unfold Nv
  rw [show 32 * i = 32 + 32 * (i - 1) by omega, show 1024 = 32 + 992 from rfl, pow_add, pow_add]; ring
theorem Mv_head (h1 : 1 ≤ i) : Mv i st = 255 * 256 ^ i + STv st + 256 ^ 32 * (256 ^ (32 * (i - 1)) * low + 255 * 256 ^ 864 * 256 ^ i) := by
  unfold Mv
  rw [show 32 * i = 32 + 32 * (i - 1) by omega, show 896 = 32 + 864 from rfl, pow_add, pow_add]; ring

/-- the row -/
theorem row_N (h1 : 1 ≤ i) (h25 : i ≤ 25) (hl : l ≤ 255) {u : ℕ} (hu : u < 32) : byt (Nv i l r six st) (32 * i + u) = byt r u := by
  have e : Nv i l r six st = (l * 256 ^ i + STv st) + 256 ^ (32 * i) * (r + 256 ^ (1024 - 32 * i) * six) := by
    unfold Nv; rw [show (256 : ℕ) ^ 1024 = 256 ^ (32 * i) * 256 ^ (1024 - 32 * i) by rw [← pow_add]; congr 1; omega]; ring
  rw [e, byt_hi ((head_lt' (by omega) hl).trans_le (p_le (by omega))), byt_lo (by omega)]
theorem row_M (h1 : 1 ≤ i) (h25 : i ≤ 25) {u : ℕ} (hu : u < 32) : byt (Mv i st) (32 * i + u) = 255 := by
  have e : Mv i st = (255 * 256 ^ i + STv st) + 256 ^ (32 * i) * (low + 256 ^ (896 - 31 * i) * 255) := by
    unfold Mv; rw [show (255 + 255 * 256 ^ 896) * 256 ^ i = 255 * 256 ^ i + 255 * (256 ^ (32 * i) * 256 ^ (896 - 31 * i)) by
      rw [← pow_add, show 32 * i + (896 - 31 * i) = 896 + i by omega, pow_add]; ring]; ring
  rw [e, byt_hi ((head_lt' (by omega) (le_refl 255)).trans_le (p_le (by omega))), byt_lo (by omega), low_byt u hu]
theorem Mv_lt (h25 : i ≤ 25) : Mv i st < 256 ^ 1024 := by
  have e : Mv i st = (255 * 256 ^ i + STv st + low * 256 ^ (32 * i)) + 255 * 256 ^ (896 + i) := by unfold Mv; rw [pow_add]; ring
  have h := head_row (st := st) (i := i) (l := 255) (by omega) le_rfl low_lt
  have : 256 ^ (896 + i) * 256 ≤ 256 ^ 1024 := by rw [← pow_succ]; exact p_le (by omega)
  rw [e]; omega

/-- **What the test says.** -/
theorem mask_eq {V : View} (E : Enc w V) (h31 : i ≤ 31) (hl4 : 224 ≤ l) (hl7 : l ≤ 248) (hr : r < 256 ^ 32) (e : Nat.land w (Mv i st) = Nv i l r six st) :
    1 ≤ i ∧ i ≤ V.n ∧ six = 0 ∧ byt w i = l ∧ V.mark i = 0 ∧ (∀ u < 32, byt w (32 * i + u) = byt r u) ∧ (st % 2 = 0 → byt w 0 = 255) ∧ (st < 2 → byt w 31 = 255) := by
  have mk : i ≤ 27 ∨ 29 ≤ i → byt w (896 + i) = 0 := fun h => (byt_mask e (mark_M h h31)).trans (mark_N h h31 (by omega) hr)
  have i1 : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · exact absurd (mk (Or.inl (by omega))) E.mark1.1
    · exact h
  have i28 : i ≤ 28 := by by_contra k; exact E.mark1.2 i (by omega) h31 (mk (Or.inr (by omega)))
  have lab : byt w i = l := by
    have hM : byt (Mv i st) i = 255 := by
      rw [Mv_head i1, head_byt i1 (by omega) le_rfl i (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    rw [byt_mask e hM, Nv_head i1, head_byt i1 (by omega) (by omega) i (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]; omega
  have n25 := E.n28
  have iN : i ≤ V.n := by
    by_contra k
    have := (E.blank i (by omega)).1
    rw [E.lab i i1 i28, this] at lab
    simp [Gen.code] at lab; omega
  have six0 : six = 0 := by
    have h1 : Nv i l r six st ≤ Mv i st := by rw [← e]; exact Nat.and_le_right
    have h2 := Mv_lt (st := st) (show i ≤ 25 by omega)
    by_contra k
    have h3 : 1 * 256 ^ 1024 ≤ six * 256 ^ 1024 := Nat.mul_le_mul_right _ (by omega)
    have h4 : six * 256 ^ 1024 ≤ Nv i l r six st := by unfold Nv; omega
    omega
  refine ⟨i1, iN, six0, lab, ?_, fun u hu => ?_, fun h => ?_, fun h => ?_⟩
  · rw [← E.mark i i1 i28]; exact mk (Or.inl (by omega))
  · rw [byt_mask e (row_M i1 (by omega) hu), row_N i1 (by omega) (by omega) hu]
  · refine byt_full e ?_
    rw [Nv_head i1, head_byt i1 (by omega) (by omega) 0 (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega), h]
  · refine byt_full e ?_
    rw [Nv_head i1, head_byt i1 (by omega) (by omega) 31 (by omega), if_neg (by omega), if_pos rfl, if_neg (by omega)]; omega
end
end T25.GenX
