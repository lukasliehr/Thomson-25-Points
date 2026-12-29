module
public import T25.LaneDef
public import Mathlib.Data.Nat.Bitwise
/-! Lanes, part 1: what the operations of `T25.LaneDef` do in one lane. The general lemmas are for a width `w`; `ln` is the width 32. -/
@[expose] public section
namespace T25.Lane
/-! ## fields of width `w` -/
/-- field `l` of width `w` -/
def fd (w X l : Nat) : Nat := (X >>> (w * l)) % 2 ^ w
theorem ln_fd (X l : Nat) : ln X l = fd 32 X l := rfl
theorem land_def (a b : Nat) : Nat.land a b = a &&& b := rfl
theorem lor_def (a b : Nat) : Nat.lor a b = a ||| b := rfl
theorem xor_def (a b : Nat) : Nat.xor a b = a ^^^ b := rfl
theorem shl_def (a b : Nat) : Nat.shiftLeft a b = a <<< b := rfl
theorem shr_def (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl
theorem add_def (a b : Nat) : Nat.add a b = a + b := rfl
theorem sub_def (a b : Nat) : Nat.sub a b = a - b := rfl
theorem mul_def (a b : Nat) : Nat.mul a b = a * b := rfl

theorem fd_lt (w X l : Nat) : fd w X l < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
theorem bit_fd (w X l b : Nat) : (fd w X l).testBit b = (decide (b < w) && X.testBit (w * l + b)) := by
  unfold fd; rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
theorem bit_of_fd {w : Nat} (hw : 0 < w) (X i : Nat) : X.testBit i = (fd w X (i / w)).testBit (i % w) := by
  rw [bit_fd, decide_eq_true (Nat.mod_lt _ hw), Bool.true_and, Nat.div_add_mod]
theorem fd_ext {w : Nat} (hw : 0 < w) {X Y : Nat} (h : ∀ l, fd w X l = fd w Y l) : X = Y :=
  Nat.eq_of_testBit_eq fun i => by rw [bit_of_fd hw, bit_of_fd hw Y, h]
theorem fd_zero (w l : Nat) : fd w 0 l = 0 := by unfold fd; simp
theorem fd_at_zero (w X : Nat) : fd w X 0 = X % 2 ^ w := by unfold fd; simp
theorem fd_succ (w X l : Nat) : fd w X (l + 1) = fd w (X / 2 ^ w) l := by
  unfold fd; rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_add, Nat.mul_succ, Nat.add_comm w]
theorem fd_of_lt {w K X l : Nat} (h : X < 2 ^ (w * K)) (hl : K ≤ l) : fd w X l = 0 := by
  unfold fd; rw [Nat.shiftRight_eq_zero, Nat.zero_mod]
  exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w hl))
theorem lt_of_fd {w : Nat} (hw : 0 < w) {K X : Nat} (h : ∀ l, K ≤ l → fd w X l = 0) : X < 2 ^ (w * K) := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [bit_of_fd hw, h _ ((Nat.le_div_iff_mul_le hw).2 (by rwa [Nat.mul_comm])), Nat.zero_testBit]
theorem fd_land (w X Y l : Nat) : fd w (X &&& Y) l = fd w X l &&& fd w Y l := by
  apply Nat.eq_of_testBit_eq; intro b; simp only [bit_fd, Nat.testBit_and]; cases decide (b < w) <;> simp
theorem fd_lor (w X Y l : Nat) : fd w (X ||| Y) l = fd w X l ||| fd w Y l := by
  apply Nat.eq_of_testBit_eq; intro b; simp only [bit_fd, Nat.testBit_or]; cases decide (b < w) <;> simp
theorem fd_xor (w X Y l : Nat) : fd w (X ^^^ Y) l = fd w X l ^^^ fd w Y l := by
  apply Nat.eq_of_testBit_eq; intro b; simp only [bit_fd, Nat.testBit_xor]; cases decide (b < w) <;> simp

theorem fd_add {w : Nat} {X Y : Nat} (h : ∀ l, fd w X l + fd w Y l < 2 ^ w) (l : Nat) : fd w (X + Y) l = fd w X l + fd w Y l := by
  induction l generalizing X Y with
  | zero => have := h 0; simp only [fd_at_zero] at *; rw [Nat.add_mod, Nat.mod_eq_of_lt this]
  | succ l ih =>
    have h0 := h 0
    simp only [fd_at_zero] at h0
    have e : (X + Y) / 2 ^ w = X / 2 ^ w + Y / 2 ^ w := by
      rw [Nat.add_div (Nat.two_pow_pos w), if_neg (Nat.not_le.2 h0), Nat.add_zero]
    rw [fd_succ, fd_succ, fd_succ, e]
    exact ih fun l => by have := h (l + 1); rwa [fd_succ, fd_succ] at this
theorem fd_mul {w c : Nat} {X : Nat} (h : ∀ l, c * fd w X l < 2 ^ w) (l : Nat) : fd w (c * X) l = c * fd w X l := by
  induction l generalizing X with
  | zero => have := h 0; simp only [fd_at_zero] at *; rw [Nat.mul_mod, Nat.mul_mod_mod, Nat.mod_mul_mod] ; rw [← Nat.mod_eq_of_lt this, Nat.mul_mod_mod]
  | succ l ih =>
    have h0 := h 0
    simp only [fd_at_zero] at h0
    have e : (c * X) / 2 ^ w = c * (X / 2 ^ w) := by
      conv => lhs; rw [← Nat.div_add_mod X (2 ^ w), Nat.mul_add, Nat.mul_left_comm]
      rw [Nat.mul_add_div (Nat.two_pow_pos w), Nat.div_eq_of_lt h0, Nat.add_zero]
    rw [fd_succ, fd_succ, e]
    exact ih fun l => by have := h (l + 1); rwa [fd_succ] at this
theorem le_of_fd {w : Nat} (hw : 0 < w) {X Y : Nat} (h : ∀ l, fd w Y l ≤ fd w X l) : Y ≤ X := by
  induction Y using Nat.strongRecOn generalizing X with
  | ind Y ih =>
    rcases Nat.eq_zero_or_pos Y with rfl | hY
    · exact Nat.zero_le _
    · have h1 := ih (Y / 2 ^ w) (Nat.div_lt_self hY (Nat.one_lt_two_pow (by omega))) (X := X / 2 ^ w)
        fun l => by have := h (l + 1); rwa [fd_succ, fd_succ] at this
      have h0 := h 0
      simp only [fd_at_zero] at h0
      rw [← Nat.div_add_mod Y (2 ^ w), ← Nat.div_add_mod X (2 ^ w)]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ h1) h0
theorem fd_sub {w : Nat} (hw : 0 < w) {X Y : Nat} (h : ∀ l, fd w Y l ≤ fd w X l) (l : Nat) : fd w (X - Y) l = fd w X l - fd w Y l := by
  -- the difference is the sum of the differences of the fields; it is found by adding back
  suffices H : ∃ D, X = D + Y ∧ ∀ l, fd w D l = fd w X l - fd w Y l by
    obtain ⟨D, e, hD⟩ := H
    rw [← hD l, e, Nat.add_sub_cancel]
  clear l
  induction X using Nat.strongRecOn generalizing Y with
  | ind X ih =>
    rcases Nat.eq_zero_or_pos X with rfl | hX
    · have : Y = 0 := Nat.le_zero.1 (le_of_fd hw h)
      subst this; exact ⟨0, rfl, fun l => by rw [fd_zero]⟩
    · obtain ⟨D, e, hD⟩ := ih (X / 2 ^ w) (Nat.div_lt_self hX (Nat.one_lt_two_pow (by omega))) (Y := Y / 2 ^ w)
        fun l => by have := h (l + 1); rwa [fd_succ, fd_succ] at this
      have h0 := h 0
      simp only [fd_at_zero] at h0
      have hx := Nat.mod_lt X (Nat.two_pow_pos w)
      refine ⟨2 ^ w * D + (X % 2 ^ w - Y % 2 ^ w), ?_, ?_⟩
      · have hy := Nat.div_add_mod Y (2 ^ w)
        have hx' := Nat.div_add_mod X (2 ^ w)
        rw [e, Nat.mul_add] at hx'; omega
      · intro l
        cases l with
        | zero => simp only [fd_at_zero]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        | succ l => rw [fd_succ, fd_succ, fd_succ, ← hD l, Nat.mul_add_div (Nat.two_pow_pos w), Nat.div_eq_of_lt (by omega), Nat.add_zero]
/-- shift to the right inside the fields, with a mask that takes no bit of the neighbour -/
theorem fd_shr {w i : Nat} {M : Nat} (hi : i ≤ w) (hM : ∀ l, fd w M l < 2 ^ (w - i)) (X l : Nat) :
    fd w ((X >>> i) &&& M) l = (fd w X l >>> i) &&& fd w M l := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [bit_fd, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, bit_fd, bit_fd]
  by_cases hb : b < w - i
  · rw [decide_eq_true (show b < w by omega), decide_eq_true (show i + b < w by omega), show i + (w * l + b) = w * l + (i + b) by omega]; simp
  · have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hM l) (Nat.pow_le_pow_right (by decide) (Nat.not_lt.1 hb)))
    rw [bit_fd] at this
    cases h : decide (b < w) <;> simp_all
/-- shift to the right without a mask: the top gets the low bits of the next field -/
theorem fd_shr' {w i : Nat} (hi : i ≤ w) (X l : Nat) : fd w (X >>> i) l = (fd w X l >>> i) + (fd w X (l + 1) % 2 ^ i) <<< (w - i) := by
  rw [Nat.add_comm, Nat.shiftLeft_eq, Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt]
  · apply Nat.eq_of_testBit_eq; intro b
    rw [Nat.testBit_or, Nat.testBit_two_pow_mul, bit_fd, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, bit_fd, bit_fd]
    by_cases hb : b < w - i
    · rw [decide_eq_true (show b < w by omega), decide_eq_true (show i + b < w by omega), decide_eq_false (show ¬ b ≥ w - i by omega), show i + (w * l + b) = w * l + (i + b) by omega]; simp
    · rw [decide_eq_false (show ¬ i + b < w by omega), decide_eq_true (show b ≥ w - i by omega)]
      by_cases hb' : b < w
      · rw [decide_eq_true hb', decide_eq_true (show b - (w - i) < i by omega), decide_eq_true (show b - (w - i) < w by omega),
          show w * (l + 1) + (b - (w - i)) = i + (w * l + b) by rw [Nat.mul_succ]; omega]; simp
      · rw [decide_eq_false hb', decide_eq_false (show ¬ b - (w - i) < i by omega)]; simp
  · rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos i), ← Nat.pow_add, Nat.sub_add_cancel hi]; exact fd_lt w X l
theorem fd_shl {w i X : Nat} (hi : i ≤ w) (h : ∀ l, fd w X l < 2 ^ (w - i)) (l : Nat) : fd w (X <<< i) l = fd w X l <<< i := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [bit_fd, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, bit_fd]
  by_cases hb : i ≤ b
  · rw [show w * l + b - i = w * l + (b - i) by omega]
    by_cases hb' : b < w
    · rw [decide_eq_true hb', decide_eq_true (show w * l + b ≥ i by omega), decide_eq_true (show b ≥ i from hb), decide_eq_true (show b - i < w by omega)]
    · have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (h l) (Nat.pow_le_pow_right (by decide) (show w - i ≤ b - i by omega)))
      rw [bit_fd] at this
      rw [decide_eq_false hb', this]; simp
  · rw [decide_eq_false (show ¬ b ≥ i from hb)]
    cases l with
    | zero => rw [decide_eq_false (show ¬ w * 0 + b ≥ i by omega)]; simp
    | succ l =>
      have e : w * (l + 1) + b - i = w * l + (w + b - i) := by rw [Nat.mul_succ]; omega
      have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (h l) (Nat.pow_le_pow_right (by decide) (show w - i ≤ w + b - i by omega)))
      rw [bit_fd, decide_eq_true (show w + b - i < w by omega), Bool.true_and] at this
      rw [e, this]; simp
theorem fd_up (w X d l : Nat) : fd w (X <<< (w * d)) l = if d ≤ l then fd w X (l - d) else 0 := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [bit_fd, Nat.testBit_shiftLeft]
  by_cases hb : b < w
  · split
    · rename_i h
      have h' := Nat.mul_le_mul_left w h
      rw [bit_fd, decide_eq_true (show w * l + b ≥ w * d by omega), show w * l + b - w * d = w * (l - d) + b by rw [Nat.mul_sub]; omega]; simp
    · rename_i h
      have h' := Nat.mul_le_mul_left w (show l + 1 ≤ d by omega)
      rw [Nat.mul_succ] at h'
      rw [decide_eq_false (show ¬ w * l + b ≥ w * d by omega)]; simp
  · rw [decide_eq_false hb]; split <;> simp [bit_fd, hb]
theorem fd_down (w X d l : Nat) : fd w (X >>> (w * d)) l = fd w X (l + d) := by
  unfold fd; rw [← Nat.shiftRight_add, Nat.mul_add, Nat.add_comm]

/-! ## lanes -/
theorem ln_lt (X l : Nat) : ln X l < 2 ^ 32 := fd_lt 32 X l
theorem bit_ln (X l b : Nat) : (ln X l).testBit b = (decide (b < 32) && X.testBit (32 * l + b)) := bit_fd 32 X l b
theorem bit_lt {X l b : Nat} (h : (ln X l).testBit b = true) : b < 32 := by
  rw [bit_ln, Bool.and_eq_true] at h; exact of_decide_eq_true h.1
theorem bit_ge {X l b : Nat} (h : 32 ≤ b) : (ln X l).testBit b = false := by
  rw [bit_ln, decide_eq_false (Nat.not_lt.2 h), Bool.false_and]
theorem ln_ext {X Y : Nat} (h : ∀ l, ln X l = ln Y l) : X = Y := fd_ext (w := 32) (by decide) h
theorem ln_zero (l : Nat) : ln 0 l = 0 := fd_zero 32 l
theorem ln_of_ok {k X l : Nat} (h : Ok k X) (hl : 2 ^ k ≤ l) : ln X l = 0 := fd_of_lt h hl
theorem ok_of_ln {k X : Nat} (h : ∀ l, 2 ^ k ≤ l → ln X l = 0) : Ok k X := lt_of_fd (by decide) h
theorem ok_iff {k X : Nat} : Ok k X ↔ ∀ l, 2 ^ k ≤ l → ln X l = 0 := ⟨fun h _ => ln_of_ok h, ok_of_ln⟩
theorem ln_ones (k l : Nat) : ln (ones k) l = if l < 2 ^ k then 1 else 0 := by
  induction k generalizing l with
  | zero =>
    show ln 1 l = _
    cases l with
    | zero => rfl
    | succ l => rw [if_neg (by omega)]; exact ln_of_ok (k := 0) (show 1 < 2 ^ (32 * 2 ^ 0) by decide) (by omega)
  | succ k ih =>
    have e : ones (k + 1) = ones k ||| ones k <<< (32 * 2 ^ k) := by rw [← Nat.shiftLeft_eq 32 k]; rfl
    have hp := Nat.two_pow_pos k
    rw [e, ln_fd, fd_lor, fd_up, ← ln_fd, ← ln_fd, ih, ih, Nat.pow_succ]
    by_cases h1 : l < 2 ^ k
    · rw [if_pos h1, if_neg (by omega), if_pos (by omega)]; rfl
    · by_cases h2 : l < 2 ^ k * 2
      · rw [if_neg h1, if_pos (by omega), if_pos (by omega), if_pos h2]; rfl
      · rw [if_neg h1, if_pos (by omega), if_neg (by omega), if_neg h2]; rfl
theorem ln_land (X Y l : Nat) : ln (Nat.land X Y) l = Nat.land (ln X l) (ln Y l) := fd_land 32 X Y l
theorem ln_lor (X Y l : Nat) : ln (Nat.lor X Y) l = Nat.lor (ln X l) (ln Y l) := fd_lor 32 X Y l
theorem ln_xor (X Y l : Nat) : ln (Nat.xor X Y) l = Nat.xor (ln X l) (ln Y l) := fd_xor 32 X Y l
theorem ln_add {X Y : Nat} (h : ∀ l, ln X l + ln Y l < 2 ^ 32) (l : Nat) : ln (Nat.add X Y) l = ln X l + ln Y l := fd_add (w := 32) h l
theorem ln_sub {X Y : Nat} (h : ∀ l, ln Y l ≤ ln X l) (l : Nat) : ln (Nat.sub X Y) l = ln X l - ln Y l := fd_sub (w := 32) (by decide) h l
theorem ln_mul {c X : Nat} (h : ∀ l, c * ln X l < 2 ^ 32) (l : Nat) : ln (Nat.mul c X) l = c * ln X l := fd_mul (w := 32) h l
theorem ln_const {c : Nat} (hc : c < 2 ^ 32) (k l : Nat) : ln (Nat.mul c (ones k)) l = if l < 2 ^ k then c else 0 := by
  rw [ln_mul fun l => by rw [ln_ones]; split <;> omega, ln_ones]; split <;> simp
/-- a shift inside the lanes, to the right, with a mask -/
theorem ln_shr {c i : Nat} (hc : c < 2 ^ (32 - i)) (hi : i < 32) (k X l : Nat) :
    ln (Nat.land (Nat.shiftRight X i) (Nat.mul c (ones k))) l = if l < 2 ^ k then Nat.land (ln X l >>> i) c else 0 := by
  have hc' : c < 2 ^ 32 := Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega))
  have h := fd_shr (w := 32) (i := i) (M := Nat.mul c (ones k)) (by omega)
    (fun l => by rw [← ln_fd, ln_const hc']; split; exact hc; exact Nat.two_pow_pos _) X l
  refine h.trans ?_
  rw [← ln_fd, ← ln_fd, ln_const hc']; split
  · rfl
  · exact Nat.and_zero _
/-- the same with the mask `ones k` -/
theorem ln_shr1 {i : Nat} (hi : i < 32) (k X l : Nat) :
    ln (Nat.land (Nat.shiftRight X i) (ones k)) l = if l < 2 ^ k ∧ (ln X l).testBit i = true then 1 else 0 := by
  have h := ln_shr (c := 1) (i := i) (Nat.one_lt_two_pow (by omega)) hi k X l
  rw [show Nat.mul 1 (ones k) = ones k from Nat.one_mul _] at h
  rw [h]
  by_cases hl : l < 2 ^ k
  · rw [if_pos hl, land_def, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (ln X l >>> i) with e | e <;> simp [e, hl]
  · rw [if_neg hl, if_neg fun h => hl h.1]
/-- without a mask: the top gets the low bits of the next lane -/
theorem ln_shr' {i : Nat} (hi : i ≤ 32) (X l : Nat) : ln (Nat.shiftRight X i) l = (ln X l >>> i) + (ln X (l + 1) % 2 ^ i) <<< (32 - i) := fd_shr' hi X l
theorem ln_shl {X i : Nat} (hi : i < 32) (h : ∀ l, ln X l < 2 ^ (32 - i)) (l : Nat) : ln (Nat.shiftLeft X i) l = ln X l <<< i :=
  fd_shl (w := 32) (by omega) h l
/-- shifts by lanes -/
theorem ln_up (X d l : Nat) : ln (Nat.shiftLeft X (32 * d)) l = if d ≤ l then ln X (l - d) else 0 := fd_up 32 X d l
theorem ln_down (X d l : Nat) : ln (Nat.shiftRight X (32 * d)) l = ln X (l + d) := fd_down 32 X d l
theorem ln_sp (k i X l : Nat) (hi : i < 32) : ln (sp (ones k) i X) l = if l < 2 ^ k ∧ (ln X l).testBit i then 2 ^ 32 - 1 else 0 := by
  unfold sp
  rw [ln_mul fun l => by rw [ln_shr1 hi]; split <;> decide, ln_shr1 hi]
  split <;> rfl
theorem ln_fl {k X : Nat} (h : Ok k X) (h' : Lo X) (l : Nat) : ln (fl (ones k) X) l = if ln X l = 0 then 0 else 1 := by
  unfold fl
  have hs : ∀ l, ln X l + ln (Nat.mul 2147483647 (ones k)) l < 2 ^ 32 := fun l => by
    have := h' l
    rw [ln_const (by decide)]; split <;> omega
  rw [ln_shr1 (by decide), ln_add hs, ln_const (by decide)]
  by_cases hl : l < 2 ^ k
  · have := h' l
    rw [if_pos hl, Nat.testBit_eq_decide_div_mod_eq]
    by_cases h0 : ln X l = 0
    · rw [h0]; simp
    · rw [if_neg h0, show (ln X l + 2147483647) / 2 ^ 31 = 1 by omega]; simp [hl]
  · rw [ln_of_ok h (Nat.not_lt.1 hl)]; simp [hl]
theorem fl_le {k X : Nat} (l : Nat) : ln (fl (ones k) X) l ≤ 1 := by
  unfold fl; rw [ln_shr1 (by decide)]; split <;> decide
theorem ln_mask {X : Nat} (h : ∀ l, ln X l ≤ 1) (l : Nat) : ln (Nat.mul 4294967295 X) l = if ln X l = 0 then 0 else 2 ^ 32 - 1 := by
  rw [ln_mul fun l => by have := h l; omega]
  have := h l
  split
  · rename_i e; rw [e]
  · rw [show ln X l = 1 by omega]; rfl
theorem ln_nz {k X : Nat} (h : Ok k X) (h' : Lo X) (l : Nat) : ln (nz (ones k) X) l = if ln X l = 0 then 0 else 2 ^ 32 - 1 := by
  unfold nz
  rw [ln_mask fl_le, ln_fl h h']; split <;> simp
theorem xor_full {x : Nat} (hx : x < 2 ^ 32) : Nat.xor (2 ^ 32 - 1) x = 2 ^ 32 - 1 - x := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [xor_def, Nat.testBit_xor, show 2 ^ 32 - 1 - x = 2 ^ 32 - (x + 1) by omega, Nat.testBit_two_pow_sub_succ hx, Nat.testBit_two_pow_sub_one]
  by_cases hb : b < 32
  · rw [decide_eq_true hb]; simp
  · rw [decide_eq_false hb, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.not_lt.1 hb)))]; rfl
theorem ln_nt {k X : Nat} (h : Ok k X) (l : Nat) : ln (nt (ones k) X) l = if l < 2 ^ k then 2 ^ 32 - 1 - ln X l else 0 := by
  unfold nt
  rw [ln_xor, ln_const (by decide)]
  split
  · exact xor_full (ln_lt X l)
  · rename_i hl; rw [ln_of_ok h (Nat.not_lt.1 hl)]; rfl
theorem ln_rst {k X : Nat} (h : Ok k X) (h' : Lo X) (l : Nat) : ln (rst (ones k) X) l = Nat.land (ln X l) (ln X l - 1) := by
  unfold rst
  have e : ∀ l, ln (Nat.lor X (Nat.mul 2147483648 (ones k))) l = if l < 2 ^ k then 2 ^ 31 + ln X l else 0 := fun l => by
    rw [ln_lor, ln_const (by decide)]; split
    · rw [lor_def, Nat.lor_comm]; have := Nat.two_pow_add_eq_or_of_lt (h' l) 1; rw [Nat.mul_one] at this; exact this.symm
    · rename_i hl; rw [ln_of_ok h (Nat.not_lt.1 hl)]; rfl
  rw [ln_land, ln_sub fun l => by rw [e, ln_ones]; split <;> omega, e, ln_ones]
  by_cases hl : l < 2 ^ k
  · rw [if_pos hl, if_pos hl]
    by_cases h0 : ln X l = 0
    · rw [h0]; simp
    · have h1 := h' l
      have := Nat.two_pow_add_eq_or_of_lt (show ln X l - 1 < 2 ^ 31 by omega) 1
      rw [show 2 ^ 31 + ln X l - 1 = 2 ^ 31 * 1 + (ln X l - 1) by omega, this, land_def, land_def, Nat.and_or_distrib_left, Nat.mul_one, Nat.and_two_pow,
        Nat.testBit_lt_two_pow h1]; simp
  · rw [ln_of_ok h (Nat.not_lt.1 hl)]; simp
theorem bit_and_pred (x b : Nat) : (Nat.land x (x - 1)).testBit b = true ↔ x.testBit b = true ∧ ∃ c, c < b ∧ x.testBit c = true := by
  rw [land_def, Nat.testBit_and, Bool.and_eq_true]
  induction b generalizing x with
  | zero =>
    rw [Nat.testBit_zero, Nat.testBit_zero, decide_eq_true_iff, decide_eq_true_iff]
    constructor
    · intro h; omega
    · rintro ⟨_, c, hc, _⟩; exact absurd hc (Nat.not_lt_zero c)
  | succ b ih =>
    have e : (∃ c, c < b + 1 ∧ x.testBit c = true) ↔ x % 2 = 1 ∨ ∃ c, c < b ∧ (x / 2).testBit c = true := by
      constructor
      · rintro ⟨c, hc, h⟩
        cases c with
        | zero => rw [Nat.testBit_zero, decide_eq_true_iff] at h; exact .inl h
        | succ c => rw [Nat.testBit_succ] at h; exact .inr ⟨c, by omega, h⟩
      · rintro (h | ⟨c, hc, h⟩)
        · exact ⟨0, by omega, by rw [Nat.testBit_zero, decide_eq_true_iff]; exact h⟩
        · exact ⟨c + 1, by omega, by rw [Nat.testBit_succ]; exact h⟩
    rw [e, Nat.testBit_succ, Nat.testBit_succ]
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rcases Nat.eq_zero_or_pos x with rfl | h0
      · simp
      · rw [show (x - 1) / 2 = x / 2 - 1 by omega, ih]; simp [h]
    · rw [show (x - 1) / 2 = x / 2 by omega]; simp [h]
theorem bit_rst {k X : Nat} (h : Ok k X) (h' : Lo X) (l b : Nat) :
    (ln (rst (ones k) X) l).testBit b = true ↔ (ln X l).testBit b = true ∧ ∃ c, c < b ∧ (ln X l).testBit c = true := by
  rw [ln_rst h h', bit_and_pred]
theorem bit_lwb {k X : Nat} (h : Ok k X) (h' : Lo X) (l b : Nat) :
    (ln (lwb (ones k) X) l).testBit b = true ↔ (ln X l).testBit b = true ∧ ∀ c, c < b → (ln X l).testBit c = false := by
  have H := bit_rst h h' l b
  unfold lwb
  rw [ln_xor, xor_def, Nat.testBit_xor]
  cases h1 : (ln X l).testBit b
  · rw [h1] at H
    have : (ln (rst (ones k) X) l).testBit b = false := by rw [← Bool.not_eq_true, H]; simp
    rw [this]; simp
  · rw [h1] at H
    simp only [true_and] at H
    rw [Bool.true_xor, Bool.not_eq_true', ← Bool.not_eq_true, H]
    simp
theorem bit_dif (X Y l b : Nat) : (ln (dif X Y) l).testBit b = ((ln X l).testBit b && !(ln Y l).testBit b) := by
  unfold dif
  rw [ln_xor, ln_land, xor_def, land_def, Nat.testBit_xor, Nat.testBit_and]
  cases (ln X l).testBit b <;> cases (ln Y l).testBit b <;> rfl
theorem and_full {x : Nat} (h : x < 2 ^ 32) : x &&& (2 ^ 32 - 1) = x := by rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]
theorem ln_mux {m : Nat} (hm : Mk m) (a b l : Nat) : ln (mux m a b) l = if ln m l = 0 then ln b l else ln a l := by
  unfold mux
  rw [ln_xor, ln_land, ln_xor]
  rcases hm l with e | e
  · rw [e, if_pos rfl, land_def, Nat.and_zero]; exact Nat.xor_zero _
  · rw [e, if_neg (by decide), land_def, xor_def (ln a l), and_full (Nat.xor_lt_two_pow (ln_lt a l) (ln_lt b l)), xor_def, Nat.xor_comm, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-! ## within the width, bit 31 free, masks -/
theorem lo_iff {X : Nat} : Lo X ↔ ∀ l, (ln X l).testBit 31 = false := by
  constructor
  · intro h l; exact Nat.testBit_lt_two_pow (h l)
  · intro h l
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rcases Nat.lt_or_ge i 32 with h' | h'
    · rw [show i = 31 by omega]; exact h l
    · exact bit_ge h'
theorem lt_of_ok {k X l b : Nat} (h : Ok k X) (hb : (ln X l).testBit b = true) : l < 2 ^ k :=
  Nat.lt_of_not_le fun hl => by rw [ln_of_ok h hl, Nat.zero_testBit] at hb; cases hb
theorem lt31_of_lo {X l b : Nat} (h : Lo X) (hb : (ln X l).testBit b = true) : b < 31 :=
  Nat.lt_of_not_le fun hl => by
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (h l) (Nat.pow_le_pow_right (by decide) hl))] at hb; cases hb
theorem bit_land (X Y l b : Nat) : (ln (Nat.land X Y) l).testBit b = ((ln X l).testBit b && (ln Y l).testBit b) := by rw [ln_land]; exact Nat.testBit_and ..
theorem bit_lor (X Y l b : Nat) : (ln (Nat.lor X Y) l).testBit b = ((ln X l).testBit b || (ln Y l).testBit b) := by rw [ln_lor]; exact Nat.testBit_or ..
theorem bit_xor (X Y l b : Nat) : (ln (Nat.xor X Y) l).testBit b = ((ln X l).testBit b ^^ (ln Y l).testBit b) := by rw [ln_xor]; exact Nat.testBit_xor ..
theorem bit_nt {k X : Nat} (h : Ok k X) (l b : Nat) : (ln (nt (ones k) X) l).testBit b = (decide (l < 2 ^ k) && decide (b < 32) && !(ln X l).testBit b) := by
  rw [ln_nt h]; split
  · rename_i hl
    rw [show 2 ^ 32 - 1 - ln X l = 2 ^ 32 - (ln X l + 1) by omega, Nat.testBit_two_pow_sub_succ (ln_lt X l)]; simp [hl]
  · rename_i hl; simp [hl]

theorem ok_zero (k : Nat) : Ok k 0 := Nat.two_pow_pos _
theorem ok_ones (k : Nat) : Ok k (ones k) := ok_of_ln fun l h => by rw [ln_ones, if_neg (Nat.not_lt.2 h)]
theorem ok_const {c : Nat} (hc : c < 2 ^ 32) (k : Nat) : Ok k (Nat.mul c (ones k)) := ok_of_ln fun l h => by rw [ln_const hc, if_neg (Nat.not_lt.2 h)]
theorem ok_landl {k X : Nat} (h : Ok k X) (Y : Nat) : Ok k (Nat.land X Y) := Nat.lt_of_le_of_lt Nat.and_le_left h
theorem ok_landr {k Y : Nat} (X : Nat) (h : Ok k Y) : Ok k (Nat.land X Y) := Nat.lt_of_le_of_lt Nat.and_le_right h
theorem ok_lor {k X Y : Nat} (h : Ok k X) (h' : Ok k Y) : Ok k (Nat.lor X Y) := Nat.or_lt_two_pow h h'
theorem ok_xor {k X Y : Nat} (h : Ok k X) (h' : Ok k Y) : Ok k (Nat.xor X Y) := Nat.xor_lt_two_pow h h'
theorem ok_shr {k X : Nat} (h : Ok k X) (i : Nat) : Ok k (Nat.shiftRight X i) := Nat.lt_of_le_of_lt (Nat.shiftRight_le X i) h
theorem ok_sub {k X : Nat} (h : Ok k X) (Y : Nat) : Ok k (Nat.sub X Y) := Nat.lt_of_le_of_lt (Nat.sub_le X Y) h
theorem ok_sp (k i X : Nat) (hi : i < 32) : Ok k (sp (ones k) i X) := ok_of_ln fun l h => by rw [ln_sp k i X l hi, if_neg fun h' => Nat.not_lt.2 h h'.1]
theorem ok_fl (k X : Nat) : Ok k (fl (ones k) X) := ok_landr _ (ok_ones k)
theorem ok_mask {k X : Nat} (h : Ok k X) (h' : ∀ l, ln X l ≤ 1) : Ok k (Nat.mul 4294967295 X) := ok_of_ln fun l hl => by rw [ln_mask h', ln_of_ok h hl, if_pos rfl]
theorem ok_nz (k X : Nat) : Ok k (nz (ones k) X) := ok_mask (ok_fl k X) fl_le
theorem ok_nt {k X : Nat} (h : Ok k X) : Ok k (nt (ones k) X) := ok_xor (ok_const (by decide) k) h
theorem ok_rst {k X : Nat} (O : Nat) (h : Ok k X) : Ok k (rst O X) := ok_landl h _
theorem ok_lwb {k X : Nat} (O : Nat) (h : Ok k X) : Ok k (lwb O X) := ok_xor h (ok_rst O h)
theorem ok_dif {k X : Nat} (h : Ok k X) (Y : Nat) : Ok k (dif X Y) := ok_xor h (ok_landl h Y)
theorem ok_mux {k a b : Nat} (m : Nat) (h : Ok k a) (h' : Ok k b) : Ok k (mux m a b) := ok_xor h' (ok_landl (ok_xor h h') m)

theorem lo_of_le {X n : Nat} (h : ∀ l, ln X l ≤ n) (hn : n < 2 ^ 31) : Lo X := fun l => Nat.lt_of_le_of_lt (h l) hn
theorem lo_zero : Lo 0 := fun l => by rw [ln_zero]; decide
theorem lo_const {c : Nat} (hc : c < 2 ^ 31) (k : Nat) : Lo (Nat.mul c (ones k)) := fun l => by rw [ln_const (by omega)]; split <;> omega
theorem lo_ones (k : Nat) : Lo (ones k) := fun l => by rw [ln_ones]; split <;> decide
theorem lo_landl {X : Nat} (h : Lo X) (Y : Nat) : Lo (Nat.land X Y) := fun l => by rw [ln_land]; exact Nat.lt_of_le_of_lt Nat.and_le_left (h l)
theorem lo_landr {Y : Nat} (X : Nat) (h : Lo Y) : Lo (Nat.land X Y) := fun l => by rw [ln_land]; exact Nat.lt_of_le_of_lt Nat.and_le_right (h l)
theorem lo_lor {X Y : Nat} (h : Lo X) (h' : Lo Y) : Lo (Nat.lor X Y) := fun l => by rw [ln_lor]; exact Nat.or_lt_two_pow (h l) (h' l)
theorem lo_xor {X Y : Nat} (h : Lo X) (h' : Lo Y) : Lo (Nat.xor X Y) := fun l => by rw [ln_xor]; exact Nat.xor_lt_two_pow (h l) (h' l)
theorem lo_fl (k X : Nat) : Lo (fl (ones k) X) := lo_of_le fl_le (by decide)
theorem lo_rst {X : Nat} (O : Nat) (h : Lo X) : Lo (rst O X) := lo_landl h _
theorem lo_lwb {X : Nat} (O : Nat) (h : Lo X) : Lo (lwb O X) := lo_xor h (lo_rst O h)
theorem lo_dif {X : Nat} (h : Lo X) (Y : Nat) : Lo (dif X Y) := lo_xor h (lo_landl h Y)
theorem lo_mux {a b : Nat} (m : Nat) (h : Lo a) (h' : Lo b) : Lo (mux m a b) := lo_xor h' (lo_landl (lo_xor h h') m)

theorem mk_zero : Mk 0 := fun l => .inl (ln_zero l)
theorem mk_full (k : Nat) : Mk (Nat.mul 4294967295 (ones k)) := fun l => by rw [ln_const (by decide)]; split; exact .inr rfl; exact .inl rfl
theorem mk_sp (k i X : Nat) (hi : i < 32) : Mk (sp (ones k) i X) := fun l => by rw [ln_sp k i X l hi]; split; exact .inr rfl; exact .inl rfl
theorem mk_mask {X : Nat} (h : ∀ l, ln X l ≤ 1) : Mk (Nat.mul 4294967295 X) := fun l => by rw [ln_mask h]; split; exact .inl rfl; exact .inr rfl
theorem mk_nz (k X : Nat) : Mk (nz (ones k) X) := mk_mask fl_le
theorem mk_land {X Y : Nat} (h : Mk X) (h' : Mk Y) : Mk (Nat.land X Y) := fun l => by
  rw [ln_land]; rcases h l with e | e <;> rcases h' l with e' | e' <;> rw [e, e'] <;> decide
theorem mk_lor {X Y : Nat} (h : Mk X) (h' : Mk Y) : Mk (Nat.lor X Y) := fun l => by
  rw [ln_lor]; rcases h l with e | e <;> rcases h' l with e' | e' <;> rw [e, e'] <;> decide
theorem mk_xor {X Y : Nat} (h : Mk X) (h' : Mk Y) : Mk (Nat.xor X Y) := fun l => by
  rw [ln_xor]; rcases h l with e | e <;> rcases h' l with e' | e' <;> rw [e, e'] <;> decide
theorem mk_nt {X : Nat} (k : Nat) (h : Mk X) : Mk (nt (ones k) X) := mk_xor (mk_full k) h
theorem mk_dif {X Y : Nat} (h : Mk X) (h' : Mk Y) : Mk (dif X Y) := mk_xor h (mk_land h h')
theorem mk_mux {m a b : Nat} (hm : Mk m) (h : Mk a) (h' : Mk b) : Mk (mux m a b) := fun l => by rw [ln_mux hm]; split; exact h' l; exact h l
/-- a lane of a mask is full if one bit is set -/
theorem mk_bit {X : Nat} (h : Mk X) (l : Nat) {b : Nat} (hb : b < 32) : (ln X l).testBit b = decide (ln X l ≠ 0) := by
  rcases h l with e | e
  · rw [e]; simp
  · rw [e, Nat.testBit_two_pow_sub_one]; simp [hb]
theorem ln_land_mk {m : Nat} (hm : Mk m) (X l : Nat) : ln (Nat.land X m) l = if ln m l = 0 then 0 else ln X l := by
  rw [ln_land]; rcases hm l with e | e
  · rw [e, if_pos rfl]; exact Nat.and_zero _
  · rw [e, if_neg (by decide)]; exact and_full (ln_lt X l)
theorem ln_nt_mk {k X : Nat} (h : Ok k X) (hm : Mk X) {l : Nat} (hl : l < 2 ^ k) : ln (nt (ones k) X) l = if ln X l = 0 then 2 ^ 32 - 1 else 0 := by
  rw [ln_nt h, if_pos hl]; rcases hm l with e | e <;> rw [e] <;> decide

/-! ## the union of rows -/
/-- the union as a recursion -/
def selR (O : Nat) (r : Nat → Nat) (Y : Nat) (n : Nat) : Nat :=
  Nat.rec (Nat.land (r 1) (sp O 1 Y)) (fun n s => Nat.lor s (Nat.land (r (n + 2)) (sp O (n + 2) Y))) n
theorem sel_eq (O : Nat) (r : Nat → Nat) (Y : Nat) : sel O r Y = selR O r Y 24 := rfl
theorem bit_sp (k i X l b : Nat) (hi : i < 32) (hb : b < 32) : (ln (sp (ones k) i X) l).testBit b = true ↔ l < 2 ^ k ∧ (ln X l).testBit i = true := by
  rw [ln_sp k i X l hi]; split
  · rename_i h; rw [Nat.testBit_two_pow_sub_one]; simp [hb, h]
  · rename_i h; simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]; exact h
theorem bit_selR (k : Nat) (r : Nat → Nat) (Y l b n : Nat) (hn : n ≤ 24) :
    (ln (selR (ones k) r Y n) l).testBit b = true ↔ l < 2 ^ k ∧ ∃ i, 1 ≤ i ∧ i ≤ n + 1 ∧ (ln Y l).testBit i = true ∧ (ln (r i) l).testBit b = true := by
  have T : ∀ i, i < 32 → ((ln (Nat.land (r i) (sp (ones k) i Y)) l).testBit b = true ↔ l < 2 ^ k ∧ (ln Y l).testBit i = true ∧ (ln (r i) l).testBit b = true) := by
    intro i hi
    rw [bit_land, Bool.and_eq_true]
    constructor
    · rintro ⟨h1, h2⟩; have := (bit_sp k i Y l b hi (bit_lt h1)).1 h2; exact ⟨this.1, this.2, h1⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h3, (bit_sp k i Y l b hi (bit_lt h3)).2 ⟨h1, h2⟩⟩
  induction n with
  | zero =>
    show (ln (Nat.land (r 1) (sp (ones k) 1 Y)) l).testBit b = true ↔ _
    rw [T 1 (by omega)]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, 1, by omega, by omega, h2⟩
    · rintro ⟨h1, i, h2, h3, h4⟩; rw [show i = 1 by omega] at h4; exact ⟨h1, h4⟩
  | succ n ih =>
    show (ln (Nat.lor (selR (ones k) r Y n) (Nat.land (r (n + 2)) (sp (ones k) (n + 2) Y))) l).testBit b = true ↔ _
    rw [bit_lor, Bool.or_eq_true]
    refine Iff.trans (or_congr (ih (by omega)) (T (n + 2) (by omega))) ?_
    constructor
    · rintro (⟨h1, i, h2, h3, h4⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, i, h2, by omega, h4⟩
      · exact ⟨h1, n + 2, by omega, by omega, h2⟩
    · rintro ⟨h1, i, h2, h3, h4⟩
      rcases Nat.lt_or_ge i (n + 2) with h | h
      · exact .inl ⟨h1, i, h2, by omega, h4⟩
      · rw [show i = n + 2 by omega] at h4; exact .inr ⟨h1, h4⟩
theorem bit_sel (k : Nat) (r : Nat → Nat) (Y l b : Nat) :
    (ln (sel (ones k) r Y) l).testBit b = true ↔ l < 2 ^ k ∧ ∃ i, 1 ≤ i ∧ i ≤ 25 ∧ (ln Y l).testBit i = true ∧ (ln (r i) l).testBit b = true := by
  rw [sel_eq]; exact bit_selR k r Y l b 24 (Nat.le_refl _)
theorem ok_sel (k : Nat) (r : Nat → Nat) (Y : Nat) : Ok k (sel (ones k) r Y) := ok_of_ln fun l h => by
  apply Nat.eq_of_testBit_eq; intro b
  rw [Nat.zero_testBit, ← Bool.not_eq_true, bit_sel]; exact fun h' => Nat.not_lt.2 h h'.1
theorem lo_sel (k : Nat) {r : Nat → Nat} (hr : ∀ i, Lo (r i)) (Y : Nat) : Lo (sel (ones k) r Y) := lo_iff.2 fun l => by
  rw [← Bool.not_eq_true, bit_sel]; rintro ⟨_, i, _, _, _, h⟩; rw [lo_iff.1 (hr i) l] at h; cases h
/-- only the rows 1..25 count -/
theorem lo_sel' (k : Nat) {r : Nat → Nat} (hr : ∀ i, 1 ≤ i → i ≤ 25 → Lo (r i)) (Y : Nat) : Lo (sel (ones k) r Y) := lo_iff.2 fun l => by
  rw [← Bool.not_eq_true, bit_sel]; rintro ⟨_, i, h1, h2, _, h⟩; rw [lo_iff.1 (hr i h1 h2) l] at h; cases h
end T25.Lane
