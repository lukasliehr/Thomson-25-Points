import T25.FinLaneW
import T25.RuleNine
import T25.LaneJoin
/-! The test of finished hulls in lanes, part 5: a lane that is the triangulation of a minimizer survives the test. -/
noncomputable section
namespace T25.Lane.Hl
open Finset T25.Hull27 CaseGeometry T25.HC9
open T25.HC1 (tri_facts)
set_option linter.unusedVariables false
variable {k l : Nat}

/-! ## labels from the planes -/
/-- the four planes of the labels: vertices 1 .. 25, plane 3 excludes the others -/
structure Pls (k : Nat) (p : Nat → Nat) : Prop where
  ok : ∀ i, Ok k (p i)
  b : ∀ i l u, (ln (p i) l).testBit u = true → 1 ≤ u ∧ u ≤ 25
  d : ∀ i l u, i < 3 → (ln (p 3) l).testBit u = true → (ln (p i) l).testBit u = false
def lab (p : Nat → Nat) (l u : Nat) : Nat := ((ln (p 0) l).testBit u).toNat + 2 * ((ln (p 1) l).testBit u).toNat + 4 * ((ln (p 2) l).testBit u).toNat + 8 * ((ln (p 3) l).testBit u).toNat
variable {p : Nat → Nat}
theorem lab_le (H : Pls k p) (l u : Nat) : lab p l u ≤ 8 := by
  unfold lab
  by_cases h : (ln (p 3) l).testBit u = true
  · rw [h, H.d 0 l u (by decide) h, H.d 1 l u (by decide) h, H.d 2 l u (by decide) h]; decide
  · rw [Bool.not_eq_true] at h; rw [h]
    cases (ln (p 0) l).testBit u <;> cases (ln (p 1) l).testBit u <;> cases (ln (p 2) l).testBit u <;> decide
theorem dgt_ln (H : Pls k p) {x : Nat} (hx : x < 32) (l : Nat) : ln (dgt (ones k) p x) l = 4 * lab p l x := by
  have B : ∀ i l, ln (Nat.land (Nat.shiftRight (p i) x) (ones k)) l = ((ln (p i) l).testBit x).toNat := fun i l => by
    rw [ln_shr1 hx]
    by_cases h : (ln (p i) l).testBit x = true
    · rw [if_pos ⟨lt_of_ok (H.ok i) h, h⟩, h]; rfl
    · rw [if_neg fun q => h q.2, Bool.eq_false_iff.mpr h]; rfl
  have S : ∀ i j, j < 30 → ln (Nat.shiftLeft (Nat.land (Nat.shiftRight (p i) x) (ones k)) j) l = ((ln (p i) l).testBit x).toNat <<< j := fun i j hj => by
    rw [ln_shl (by omega) fun l => ?_, B]
    rw [B]; exact Nat.lt_of_le_of_lt (Bool.toNat_le _) (Nat.one_lt_two_pow (by omega))
  unfold dgt
  rw [ln_lor, ln_lor, ln_lor, S 0 2 (by decide), S 1 3 (by decide), S 2 4 (by decide), S 3 5 (by decide)]
  unfold lab
  cases (ln (p 0) l).testBit x <;> cases (ln (p 1) l).testBit x <;> cases (ln (p 2) l).testBit x <;> cases (ln (p 3) l).testBit x <;> rfl
/-- colours of the labels -/
def cl (r : Nat) : Nat := if r = 0 then 0 else if r ≤ 3 then 1 else if r ≤ 6 then 2 else 3
/-- the planes of the colours -/
def pc1 (p : Nat → Nat) : Nat := Nat.lor (p 3) (p 2)
def pc0 (p : Nat → Nat) : Nat := Nat.lor (p 3) (Nat.lor (Nat.land (p 2) (Nat.land (p 1) (p 0))) (dif (Nat.lor (p 1) (p 0)) (p 2)))
theorem col_ln (H : Pls k p) (l u : Nat) : 2 * ((ln (pc1 p) l).testBit u).toNat + ((ln (pc0 p) l).testBit u).toNat = cl (lab p l u) := by
  unfold pc1 pc0 lab
  rw [bit_lor, bit_lor, bit_lor, bit_land, bit_land, bit_dif, bit_lor]
  by_cases h : (ln (p 3) l).testBit u = true
  · rw [h, H.d 0 l u (by decide) h, H.d 1 l u (by decide) h, H.d 2 l u (by decide) h]; rfl
  · rw [Bool.not_eq_true] at h; rw [h]
    cases (ln (p 0) l).testBit u <;> cases (ln (p 1) l).testBit u <;> cases (ln (p 2) l).testBit u <;> rfl
theorem pc1_le (H : Pls k p) (l u : Nat) (h : (ln (pc1 p) l).testBit u = true) : 1 ≤ u ∧ u ≤ 25 := by
  unfold pc1 at h; rw [bit_lor, Bool.or_eq_true] at h; exact h.elim (H.b 3 l u) (H.b 2 l u)
theorem pc0_le (H : Pls k p) (l u : Nat) (h : (ln (pc0 p) l).testBit u = true) : 1 ≤ u ∧ u ≤ 25 := by
  unfold pc0 at h; rw [bit_lor, bit_lor, bit_land, bit_dif, bit_lor, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h with h | ⟨h, -⟩ | ⟨h | h, -⟩
  · exact H.b 3 l u h
  · exact H.b 2 l u h
  · exact H.b 1 l u h
  · exact H.b 0 l u h
theorem ok_pc1 (H : Pls k p) : Ok k (pc1 p) := ok_lor (H.ok 3) (H.ok 2)
theorem ok_pc0 (H : Pls k p) : Ok k (pc0 p) := ok_lor (H.ok 3) (ok_lor (ok_landl (H.ok 2) _) (ok_dif (ok_lor (H.ok 1) (H.ok 0)) _))

/-! ## the weights of the labels -/
theorem lbl_ln (H : Pls k p) (l u : Nat) {r : Nat} (hr : r < 8) : (ln (lbl (ones k) p r) l).testBit u = true ↔ (1 ≤ u ∧ u ≤ 25) ∧ lab p l u = r + 1 := by
  have key : (ln (lbl (ones k) p r) l).testBit u = decide (lab p l u = r + 1) := by
    unfold lab
    have h3 : (ln (p 3) l).testBit u = true ∨ (ln (p 3) l).testBit u = false := by cases (ln (p 3) l).testBit u <;> simp
    have h : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
    have c : lbl (ones k) p 0 = dif (dif (p 0) (p 1)) (p 2) ∧ lbl (ones k) p 1 = dif (dif (p 1) (p 0)) (p 2) ∧ lbl (ones k) p 2 = dif (Nat.land (p 1) (p 0)) (p 2) ∧
      lbl (ones k) p 3 = dif (dif (p 2) (p 1)) (p 0) ∧ lbl (ones k) p 4 = dif (Nat.land (p 2) (p 0)) (p 1) ∧ lbl (ones k) p 5 = dif (Nat.land (p 2) (p 1)) (p 0) ∧
      lbl (ones k) p 6 = Nat.land (Nat.land (p 2) (p 1)) (p 0) ∧ lbl (ones k) p 7 = p 3 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := c
    have d0 := H.d 0 l u (by decide); have d1 := H.d 1 l u (by decide); have d2 := H.d 2 l u (by decide)
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [c0, bit_dif, bit_dif]; revert d0 d1 d2; cases (ln (p 0) l).testBit u <;> cases (ln (p 1) l).testBit u <;> cases (ln (p 2) l).testBit u <;> cases (ln (p 3) l).testBit u <;> simp
    · rw [c1, bit_dif, bit_dif]; revert d0 d1 d2; cases (ln (p 0) l).testBit u <;> cases (ln (p 1) l).testBit u <;> cases (ln (p 2) l).testBit u <;> cases (ln (p 3) l).testBit u <;> simp
    · rw [c2, bit_dif, bit_land]; revert d0 d1 d2; cases (ln (p 0) l).testBit u <;> cases (ln (p 1) l).testBit u <;> cases (ln (p 2) l).testBit u <;> cases (ln (p 3) l).testBit u <;> simp
    · rw [c3, bit_dif, bit_dif]; revert d0 d1 d2; cases (ln (p 0) l).testBit u <;> cases (ln (p 1) l).testBit u <;> cases (ln (p 2) l).testBit u <;> cases (ln (p 3) l).testBit u <;> simp
    · rw [c4, bit_dif, bit_land]; revert d0 d1 d2; cases (ln (p 0) l).testBit u <;> cases (ln (p 1) l).testBit u <;> cases (ln (p 2) l).testBit u <;> cases (ln (p 3) l).testBit u <;> simp
    · rw [c5, bit_dif, bit_land]; revert d0 d1 d2; cases (ln (p 0) l).testBit u <;> cases (ln (p 1) l).testBit u <;> cases (ln (p 2) l).testBit u <;> cases (ln (p 3) l).testBit u <;> simp
    · rw [c6, bit_land, bit_land]; revert d0 d1 d2; cases (ln (p 0) l).testBit u <;> cases (ln (p 1) l).testBit u <;> cases (ln (p 2) l).testBit u <;> cases (ln (p 3) l).testBit u <;> simp
    · rw [c7]; revert d0 d1 d2; cases (ln (p 0) l).testBit u <;> cases (ln (p 1) l).testBit u <;> cases (ln (p 2) l).testBit u <;> cases (ln (p 3) l).testBit u <;> simp
  rw [key, decide_eq_true_iff]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  by_contra no
  have z : ∀ i, (ln (p i) l).testBit u = false := fun i => by rw [← Bool.not_eq_true]; exact fun q => no (H.b i l u q)
  unfold lab at h; rw [z, z, z, z] at h; simp at h
theorem ok_lbl (H : Pls k p) {r : Nat} (hr : r < 8) : Ok k (lbl (ones k) p r) := ok_of_ln fun l hl => ln_eq_zero fun u hu => by
  have h := (lbl_ln H l u hr).1 hu
  have z : ∀ i, (ln (p i) l).testBit u = false := fun i => by rw [ln_of_ok (H.ok i) hl, Nat.zero_testBit]
  have h2 := h.2; unfold lab at h2; rw [z, z, z, z] at h2; simp at h2
def wL (w : Nat → Nat) (r : Nat) : Nat := if r = 0 then 0 else w r
theorem cn_card (y n : Nat) : ((List.range n).filter y.testBit).length = ((range n).filter fun i => y.testBit i = true).card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]; congr 1; ext i; simp
theorem wgt_ln (H : Pls k p) {w : Nat → Nat} {b : Nat} (B : b + 32 * ∑ r ∈ range 8, w (r + 1) ≤ 2 ^ 31) :
    Ok k (wgt (ones k) p w b 8) ∧ (∀ l, ln (wgt (ones k) p w b 8) l ≤ 2 ^ 31) ∧ ∀ l, l < 2 ^ k → ln (wgt (ones k) p w b 8) l = b + ∑ x ∈ Icc 1 25, wL w (lab p l x) := by
  have step : ∀ n, n ≤ 8 → ∀ l, ln (wgt (ones k) p w b n) l = (if l < 2 ^ k then b else 0) + ∑ r ∈ range n, w (r + 1) * ln (pc (ones k) (lbl (ones k) p r)) l := by
    intro n
    induction n with
    | zero => intro _ l; rw [range_zero, sum_empty, Nat.add_zero]; exact ln_const (by omega) k l
    | succ n ih =>
      intro hn l
      have ih := ih (by omega)
      have le : ∀ l, ∀ m, m ≤ 8 → ∑ r ∈ range m, w (r + 1) * ln (pc (ones k) (lbl (ones k) p r)) l ≤ 32 * ∑ r ∈ range 8, w (r + 1) := fun l m hm => by
        rw [mul_sum]
        refine le_trans (sum_le_sum fun r hr => ?_) (sum_le_sum_of_subset (range_mono hm))
        rw [Nat.mul_comm 32]; exact Nat.mul_le_mul_left _ (pc_le (ok_lbl H (by have := mem_range.1 hr; omega)) l)
      have m : ∀ l, ln (Nat.mul (w (n + 1)) (pc (ones k) (lbl (ones k) p n))) l = w (n + 1) * ln (pc (ones k) (lbl (ones k) p n)) l := ln_mul fun l => by
        have := le l (n + 1) hn; rw [sum_range_succ] at this; omega
      show ln (Nat.add (wgt (ones k) p w b n) (Nat.mul (w (n + 1)) (pc (ones k) (lbl (ones k) p n)))) l = _
      rw [ln_add fun l => ?_, ih, m, sum_range_succ, Nat.add_assoc]
      rw [ih, m]
      have := le l (n + 1) hn; rw [sum_range_succ] at this; split <;> omega
  refine ⟨ok_of_ln fun l hl => ?_, fun l => ?_, ?_⟩
  · rw [step 8 (le_refl 8), if_neg (by omega), Nat.zero_add]
    exact sum_eq_zero fun r hr => by rw [ln_of_ok (ok_pc k _) hl, Nat.mul_zero]
  · rw [step 8 (le_refl 8)]
    have : ∑ r ∈ range 8, w (r + 1) * ln (pc (ones k) (lbl (ones k) p r)) l ≤ 32 * ∑ r ∈ range 8, w (r + 1) := by
      rw [mul_sum]; exact sum_le_sum fun r hr => by rw [Nat.mul_comm 32]; exact Nat.mul_le_mul_left _ (pc_le (ok_lbl H (mem_range.1 hr)) l)
    split <;> omega
  · intro l hl
    rw [step 8 (le_refl 8), if_pos hl]
    refine congrArg (b + ·) ?_
    have e : ∀ r ∈ range 8, w (r + 1) * ln (pc (ones k) (lbl (ones k) p r)) l = ∑ x ∈ Icc 1 25, if lab p l x = r + 1 then w (r + 1) else 0 := fun r hr => by
      have hr := mem_range.1 hr
      rw [ln_pc' (ok_lbl H hr), cn_card, ← sum_filter, sum_const, smul_eq_mul, Nat.mul_comm]
      congr 2; ext x
      rw [mem_filter, mem_filter, lbl_ln H l x hr, mem_range, mem_Icc]
      constructor
      · rintro ⟨-, h⟩; exact h
      · rintro h; exact ⟨by omega, h⟩
    rw [sum_congr rfl e, sum_comm]
    refine sum_congr rfl fun x _ => ?_
    have := lab_le H l x
    generalize lab p l x = q at *
    interval_cases q <;> simp [wL]

/-! ## the rows with the labels -/
def Qf (O : Nat) (p q : Nat → Nat) (x : Nat) : Nat := Nat.lor (q x) (Nat.shiftLeft (dgt O p x) 24)
/-- rows: only the vertices 1 .. 25 -/
structure Row (k : Nat) (q : Nat → Nat) : Prop where
  ok : ∀ x, Ok k (q x)
  b : ∀ x l y, (ln (q x) l).testBit y = true → 1 ≤ y ∧ y ≤ 25
variable {q : Nat → Nat}
theorem Row.lt (h : Row k q) (x l : Nat) : ln (q x) l < 2 ^ 26 := Nat.lt_pow_two_of_testBit _ fun i hi => by
  rw [← Bool.not_eq_true]; intro q; have := (h.b x l i q).2; omega
theorem Qf_ln (H : Pls k p) {x : Nat} (hx : x < 32) (l : Nat) : ln (Qf (ones k) p q x) l = Nat.lor (ln (q x) l) (lab p l x <<< 26) := by
  unfold Qf
  have s : ∀ m : Nat, (4 * m) <<< 24 = m <<< 26 := fun m => by rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; omega
  have t : ∀ l, ln (dgt (ones k) p x) l < 2 ^ (32 - 24) := fun l => by
    rw [dgt_ln H hx]; have := lab_le H l x; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 this) (by decide)
  rw [ln_lor, ln_shl (by decide) t, dgt_ln H hx, s]
theorem Qf_bit (H : Pls k p) {x : Nat} (hx : x < 32) (l : Nat) {u : Nat} (hu : u ≤ 25) : (ln (Qf (ones k) p q x) l).testBit u = (ln (q x) l).testBit u := by
  rw [Qf_ln H hx, lor_def, Nat.testBit_or, Nat.testBit_shiftLeft, decide_eq_false (by omega), Bool.false_and, Bool.or_false]
theorem Qf_dg (H : Pls k p) (R : Row k q) {x : Nat} (hx : x < 32) (l : Nat) : dg (ln (Qf (ones k) p q x) l) = 4 * lab p l x := by
  rw [Qf_ln H hx]
  have h1 := R.lt x l
  have h2 := lab_le H l x
  generalize lab p l x = m at *; generalize ln (q x) l = a at *
  unfold dg
  rw [lor_def, Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]
  have e1 : a >>> 24 &&& 60 = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    have : a / 2 ^ 24 < 4 := by omega
    interval_cases a / 2 ^ 24 <;> rfl
  rw [e1, Nat.zero_or]
  interval_cases m <;> rfl
theorem Qf_lt (H : Pls k p) (R : Row k q) {x : Nat} (hx : x < 32) (l : Nat) : ln (Qf (ones k) p q x) l < 2 ^ 31 := by
  rw [Qf_ln H hx]
  refine Nat.or_lt_two_pow (Nat.lt_of_lt_of_le (R.lt x l) (by decide)) ?_
  rw [Nat.shiftLeft_eq]; have := lab_le H l x; omega
theorem Qf_ok (H : Pls k p) (R : Row k q) {x : Nat} (hx : x < 32) : Ok k (Qf (ones k) p q x) := ok_of_ln fun l hl => by
  rw [Qf_ln H hx, ln_of_ok (R.ok x) hl]
  have z : ∀ i, (ln (p i) l).testBit x = false := fun i => by rw [ln_of_ok (H.ok i) hl, Nat.zero_testBit]
  unfold lab; rw [z, z, z, z]; rfl

theorem abv_tab : ∀ x ≤ 23, ∀ u < 32, (Nat.sub 67108864 (Nat.shiftLeft 2 x)).testBit u = (decide (x < u) && decide (u ≤ 25)) := by decide +kernel
theorem ne_tab : ∀ x ≤ 23, ∀ u < 32, (Nat.sub 4294967295 (Nat.shiftLeft 1 x)).testBit u = decide (u ≠ x) := by decide +kernel
theorem bit_con {c X u : Nat} (hc : c < 2 ^ 32) (h : Ok k X) : (ln (Nat.land X (Nat.mul c (ones k))) l).testBit u = ((ln X l).testBit u && c.testBit u) := by
  rw [bit_land, ln_const hc]
  by_cases hl : l < 2 ^ k
  · rw [if_pos hl]
  · rw [ln_of_ok h (Nat.not_lt.1 hl), Nat.zero_testBit, Bool.false_and, Bool.false_and]
/-- neighbours above `x` -/
def Nx (O : Nat) (q : Nat → Nat) (x : Nat) : Nat := Nat.land (q x) (abv O x)
theorem Nx_bit (R : Row k q) {x : Nat} (hx : x ≤ 23) (l u : Nat) : (ln (Nx (ones k) q x) l).testBit u = true ↔ (ln (q x) l).testBit u = true ∧ x < u := by
  unfold Nx abv
  rw [bit_con (c := Nat.sub 67108864 (Nat.shiftLeft 2 x)) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide)) (R.ok x), Bool.and_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    rw [abv_tab x hx u (by have := (R.b x l u h1).2; omega), Bool.and_eq_true, decide_eq_true_iff] at h2; exact ⟨h1, h2.1⟩
  · rintro ⟨h1, h2⟩
    have := (R.b x l u h1).2
    exact ⟨h1, by rw [abv_tab x hx u (by omega), decide_eq_true h2, decide_eq_true this]; rfl⟩
/-- the colours without `x` -/
def Cx (O C x : Nat) : Nat := Nat.land C (Nat.mul (Nat.sub 4294967295 (Nat.shiftLeft 1 x)) O)
theorem Cx_bit {C : Nat} (h : Ok k C) {x : Nat} (hx : x ≤ 23) (l u : Nat) : (ln (Cx (ones k) C x) l).testBit u = true ↔ u ≠ x ∧ (ln C l).testBit u = true := by
  unfold Cx
  rw [bit_con (c := Nat.sub 4294967295 (Nat.shiftLeft 1 x)) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide)) h, Bool.and_eq_true]
  constructor
  · rintro ⟨h1, h2⟩; rw [ne_tab x hx u (bit_lt h1), decide_eq_true_iff] at h2; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, by rw [ne_tab x hx u (bit_lt h2), decide_eq_true h1]⟩
theorem wd (H : Pls k p) (R : Row k q) {x : Nat} (hx : x ≤ 23) : Wd k x (Qf (ones k) p q) (Nx (ones k) q x) (dgt (ones k) p x) (pc1 p) (pc0 p)
    (Cx (ones k) (pc1 p) x) (Cx (ones k) (pc0 p) x) (Nat.land (pc1 p) (q x)) (Nat.land (pc0 p) (q x)) where
  hx := hx
  Qo y hy := Qf_ok H R (by omega)
  Ql y hy l := Qf_lt H R (by omega) l
  Qd y l hy := by rw [Qf_dg H R (by omega)]; have := lab_le H l y; omega
  No := ok_landl (R.ok x) _
  Nb l y h := by have := (Nx_bit R hx l y).1 h; exact ⟨this.2, (R.b x l y this.1).2⟩
  Lo' := ok_of_ln fun l hl => by
    rw [dgt_ln H (by omega)]
    have z : ∀ i, (ln (p i) l).testBit x = false := fun i => by rw [ln_of_ok (H.ok i) hl, Nat.zero_testBit]
    unfold lab; rw [z, z, z, z]; rfl
  Le l := by rw [dgt_ln H (by omega), Qf_dg H R (by omega)]
  c1 l u h := (pc1_le H l u h).2
  c0 l u h := (pc0_le H l u h).2
  a1o := ok_landl (ok_pc1 H) _
  a0o := ok_landl (ok_pc0 H) _
  b1o := ok_landl (ok_pc1 H) _
  b0o := ok_landl (ok_pc0 H) _
  ea1 := Cx_bit (ok_pc1 H) hx
  ea0 := Cx_bit (ok_pc0 H) hx
  eb1 l u := by
    rw [bit_land, Bool.and_eq_true]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by rw [Qf_bit H (by omega) l (pc1_le H l u h1).2]; exact h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, by rw [Qf_bit H (by omega) l (pc1_le H l u h2).2] at h1; exact h1⟩
  eb0 l u := by
    rw [bit_land, Bool.and_eq_true]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by rw [Qf_bit H (by omega) l (pc0_le H l u h1).2]; exact h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, by rw [Qf_bit H (by omega) l (pc0_le H l u h2).2] at h1; exact h1⟩

/-! ## the whole walk -/
/-- the program after the labels -/
def core (one : Nat → (Nat → Nat) → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat) → Nat) (lk : Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Nat → Nat) → Nat)
    (O m : Nat) (T : FTab) (q : Nat → Nat) (u : Nat) (p : Nat → Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat)
    (drain O m lk (fun S => Nat.land (sp O 1 u) (nt O (sp O 31 (Nat.sub (Nat.lor S (Nat.mul 2147483648 O)) (wgt O p T.w T.b 8))))) 60)
    (fun i ih => loopF (one (Nat.succ i) (Qf O p q) (Nx O q (Nat.succ i)) (dgt O p (Nat.succ i)) (Cx O (pc1 p) (Nat.succ i)) (Cx O (pc0 p) (Nat.succ i)) (Nat.land (pc1 p) (q (Nat.succ i))) (Nat.land (pc0 p) (q (Nat.succ i))))
      (fun K f => feed O m lk K f 20) ih 8 (actF O (Nat.succ i) q (Nx O q (Nat.succ i))) 0)
/-- the sum of the values with the least vertex `x` -/
def tot (k l : Nat) (w p q : Nat → Nat) (x : Nat) : Nat :=
  Rem (fun y z => vl w (KY (rw' (Qf (ones k) p q) l) (ln (pc1 p) l) (ln (pc0 p) l) x y z)) (rw' (Qf (ones k) p q) l) (ln (Nx (ones k) q x) l) (ln (actF (ones k) x q (Nx (ones k) q x)) l) (ln 0 l)
theorem last_ok {S W u : Nat} (hu : (ln u l).testBit 1 = true) (hl : l < 2 ^ k) (hS : ∀ i, ln S i < 2 ^ 31) (oW : Ok k W) (hW : ∀ i, ln W i ≤ 2 ^ 31) (h : ln S l < ln W l) :
    (ln (Nat.land (sp (ones k) 1 u) (nt (ones k) (sp (ones k) 31 (Nat.sub (Nat.lor S (Nat.mul 2147483648 (ones k))) W)))) l).testBit 1 = true := by
  have e : ∀ l, l < 2 ^ k → ln (Nat.lor S (Nat.mul 2147483648 (ones k))) l = 2 ^ 31 + ln S l := fun l hl => by
    rw [ln_lor, ln_const (by decide), if_pos hl, lor_def, Nat.lor_comm]
    have := Nat.two_pow_add_eq_or_of_lt (hS l) 1; rw [Nat.mul_one] at this; exact this.symm
  have d : ln (Nat.sub (Nat.lor S (Nat.mul 2147483648 (ones k))) W) l = 2 ^ 31 + ln S l - ln W l := by
    rw [ln_sub fun i => ?_, e l hl]
    by_cases hi : i < 2 ^ k
    · rw [e i hi]; have := hW i; omega
    · rw [ln_of_ok oW (Nat.not_lt.1 hi)]; exact Nat.zero_le _
  rw [bit_land, bit_nt (ok_sp k 31 _ (by decide)), (bit_sp k 1 u l 1 (by decide) (by decide)).2 ⟨hl, hu⟩, decide_eq_true hl, decide_eq_true (show 1 < 32 by decide)]
  have : (ln (sp (ones k) 31 (Nat.sub (Nat.lor S (Nat.mul 2147483648 (ones k))) W)) l).testBit 1 = false := by
    rw [← Bool.not_eq_true, bit_sp k 31 _ l 1 (by decide) (by decide), d]
    rintro ⟨-, q⟩
    rw [Nat.testBit_lt_two_pow (by have := hS l; omega)] at q; cases q
  rw [this]; rfl
theorem actF_ok (R : Row k q) {x : Nat} (hx : x ≤ 23) : Ok k (actF (ones k) x q (Nx (ones k) q x)) ∧
    ∀ l y, (ln (actF (ones k) x q (Nx (ones k) q x)) l).testBit y = true → (ln (Nx (ones k) q x) l).testBit y = true := by
  refine ⟨ok_landl (ok_landl (R.ok x) _) _, fun l y h => ?_⟩
  unfold actF at h; rw [bit_land, Bool.and_eq_true] at h; exact h.1
theorem core_ok (H : Pls k p) (R : Row k q) {w : Nat → Nat} (hk : k ≤ 16) {T : FTab} (hC : TabOk k T.C (gv w)) (hw : ∀ κ, w κ < 2 ^ 16) (m : Nat) {u : Nat} (hu : (ln u l).testBit 1 = true) (hl : l < 2 ^ k)
    (B : T.b + 32 * ∑ r ∈ range 8, T.w (r + 1) ≤ 2 ^ 31) (big : ∑ x ∈ Icc 1 23, tot k l w p q x < T.b + ∑ x ∈ Icc 1 25, wL T.w (lab p l x)) :
    (ln (core (oneF (ones k)) (lookQ (ones k) k (Nat.shiftLeft 32 k) T.C) (ones k) m T q u p 23 0 0 0 0 0) l).testBit 1 = true := by
  have hL : LkOk k l w (fun X => (ln X l).testBit 1 = true) (lookQ (ones k) k (Nat.shiftLeft 32 k) T.C) := fun a b c d S n f h hf => lookQ_ok (P := fun X => (ln X l).testBit 1 = true) hk hC hw h hf
  have W := wgt_ln H (w := T.w) (b := T.b) B
  have key : ∀ n, n ≤ 23 → ∀ a b c d S s, Qw k l w a b c d S s → s + ∑ x ∈ Icc 1 n, tot k l w p q x ≤ ∑ x ∈ Icc 1 23, tot k l w p q x →
      (ln (core (oneF (ones k)) (lookQ (ones k) k (Nat.shiftLeft 32 k) T.C) (ones k) m T q u p n a b c d S) l).testBit 1 = true := by
    intro n
    induction n with
    | zero =>
      intro _ a b c d S s h hs
      refine drain_ok (P := fun X => (ln X l).testBit 1 = true) hL m (n := ∑ x ∈ Icc 1 23, tot k l w p q x) (fun S h1 h2 => ?_) 60 a b c d S (h.mono (by omega))
      exact last_ok hu hl h1 W.1 W.2.1 (by rw [W.2.2 l hl]; omega)
    | succ n ih =>
      intro hn a b c d S s h hs
      rw [sum_Icc_succ_top (by omega)] at hs
      refine loopF_ok (R := fun X => (ln X l).testBit 1 = true) (wd H R (x := n + 1) hn) (w := w) hl hL m 20 (q := s + tot k l w p q (n + 1)) (fun a b c d S h' => ih (by omega) a b c d S _ h' (by omega)) 8 _ 0 a b c d S s
        (actF_ok R hn).1 (actF_ok R hn).2 h (le_refl _)
  exact key 23 (le_refl _) 0 0 0 0 0 0 (qw_zero k l w) (by omega)

/-! ## the sum over the cliques -/
theorem tot_le (H : Pls k p) (R : Row k q) (w : Nat → Nat) : ∑ x ∈ Icc 1 23, tot k l w p q x ≤
    ∑ s ∈ Tr with clq (fun x y => (ln (q x) l).testBit y) s = true, vl w (KY (rw' (Qf (ones k) p q) l) (ln (pc1 p) l) (ln (pc0 p) l) s.1 s.2.1 s.2.2) := by
  unfold tot Rem
  rw [sum_sigma']
  have inj : Set.InjOn (fun t : (_ : ℕ) × ℕ × ℕ => (t.1, t.2.1, t.2.2)) ((Icc 1 23).sigma fun x => opn (rw' (Qf (ones k) p q) l) (ln (Nx (ones k) q x) l) (ln (actF (ones k) x q (Nx (ones k) q x)) l) (ln 0 l)) := by
    rintro ⟨x, y, z⟩ - ⟨x', y', z'⟩ - e
    obtain ⟨rfl, e⟩ := Prod.mk.inj e; obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; rfl
  rw [← sum_image (f := fun s : ℕ × ℕ × ℕ => vl w (KY (rw' (Qf (ones k) p q) l) (ln (pc1 p) l) (ln (pc0 p) l) s.1 s.2.1 s.2.2)) inj]
  refine sum_le_sum_of_subset fun s hs => ?_
  obtain ⟨⟨x, y, z⟩, ht, rfl⟩ := mem_image.1 hs
  obtain ⟨hx, hm⟩ := mem_sigma.1 ht
  have hx := mem_Icc.1 hx
  obtain ⟨-, h1, h2, h3, h4, -⟩ := mem_opn.1 hm
  have h1 := (Nx_bit R hx.2 l y).1 ((actF_ok R hx.2).2 l y h1)
  have h3 := (Nx_bit R hx.2 l z).1 h3
  have by' := R.b x l y h1.1; have bz := R.b x l z h3.1
  unfold rw' at h4; rw [Qf_bit H (by omega) l bz.2] at h4
  refine mem_filter.2 ⟨mem_Tr.2 ⟨⟨mem_Icc.2 ⟨by omega, by omega⟩, mem_Icc.2 by', mem_Icc.2 bz⟩, h1.2, h2⟩, ?_⟩
  simp only [clq, Bool.and_eq_true]; exact ⟨⟨h1.1, h3.1⟩, h4⟩

/-! ## join with the rule -/
/-- label + 16 * colour behind, from a digit -/
def nm (d : Nat) : Nat := d / 4 + 16 * (d % 4)
theorem sorted3 (a b c : Nat) : let m0 := min (min a b) (min (max a b) c); let m1 := max (min a b) (min (max a b) c); let m2 := max (max a b) c;
    (a = m0 ∧ b = m1 ∧ c = m2) ∨ (a = m0 ∧ b = m2 ∧ c = m1) ∨ (a = m1 ∧ b = m0 ∧ c = m2) ∨ (a = m1 ∧ b = m2 ∧ c = m0) ∨ (a = m2 ∧ b = m0 ∧ c = m1) ∨ (a = m2 ∧ b = m1 ∧ c = m0) := by
  intro m0 m1 m2
  rcases Nat.le_total a b with h1 | h1 <;> rcases Nat.le_total b c with h2 | h2 <;> rcases Nat.le_total a c with h3 | h3 <;> omega
theorem k3_perm {a b c d e f : Nat} (ha : a < 36) (hb : b < 36) (hc : c < 36) (hd : d < 36) (he : e < 36) (hf : f < 36) (h : k3 a b c = k3 d e f) :
    (a = d ∧ b = e ∧ c = f) ∨ (a = d ∧ b = f ∧ c = e) ∨ (a = e ∧ b = d ∧ c = f) ∨ (a = e ∧ b = f ∧ c = d) ∨ (a = f ∧ b = d ∧ c = e) ∨ (a = f ∧ b = e ∧ c = d) := by
  have A := sorted3 a b c
  have D := sorted3 d e f
  have a0 : min (min a b) (min (max a b) c) < 36 := by omega
  have a1 : max (min a b) (min (max a b) c) < 36 := by omega
  have d0 : min (min d e) (min (max d e) f) < 36 := by omega
  have d1 : max (min d e) (min (max d e) f) < 36 := by omega
  unfold k3 at h
  dsimp only at A D
  generalize min (min a b) (min (max a b) c) = m0 at *; generalize max (min a b) (min (max a b) c) = m1 at *; generalize max (max a b) c = m2 at *
  generalize min (min d e) (min (max d e) f) = n0 at *; generalize max (min d e) (min (max d e) f) = n1 at *; generalize max (max d e) f = n2 at *
  have e0 : m0 = n0 := by omega
  have e1 : m1 = n1 := by omega
  have e2 : m2 = n2 := by omega
  subst e0 e1 e2
  rcases A with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases D with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
variable {C : HC1.Dat} {dl th DT h0 : ℕ}
theorem gives_perm {a b c d e f t : Nat} (ha : a < 36) (hb : b < 36) (hc : c < 36) (hd : d < 36) (he : e < 36) (hf : f < 36) (h : k3 a b c = k3 d e f)
    (g : Gives C DT h0 (nm d) (nm e) (nm f) t) : Gives C DT h0 (nm a) (nm b) (nm c) t := by
  rcases k3_perm ha hb hc hd he hf h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact g
  · exact g.swap.rot
  · exact g.swap
  · exact g.rot
  · exact g.rot.rot
  · exact g.rot.swap
/-- **What is checked about the table of the test**: `w` = value / 8 of the keys, `b` = threshold. -/
structure TabR (T : FTab) (w : Nat → Nat) (C : HC1.Dat) (DT dl th h0 b : ℕ) : Prop where
  rule : RuleOK C dl th DT h0
  col : ∀ r ≤ 8, colour DT r = cl r
  w16 : ∀ κ, w κ < 2 ^ 16
  giv : ∀ κ, w κ ≠ 0 → ∃ d0 d1 d2, d0 < 36 ∧ d1 < 36 ∧ d2 < 36 ∧ k3 d0 d1 d2 = κ ∧ Gives C DT h0 (nm d0) (nm d1) (nm d2) (8 * w κ)
  tb : T.b = 46 * 2 ^ 25 + b
  th : th ≤ 1000000 * b
  wt : ∀ r ≤ 8, 6283186 * ww dl r ≤ 1000000 * wL T.w r
  bd : T.b + 32 * ∑ r ∈ range 8, T.w (r + 1) ≤ 2 ^ 31
theorem bh_one {A B C x u : Nat} (h1 : u ≠ x) (h2 : A.testBit u = true) (h3 : B.testBit u = true) (uq : ∀ u', u' ≠ x → A.testBit u' = true → B.testBit u' = true → C.testBit u' = true → u' = u) :
    bh A B C x = (C.testBit u).toNat := by
  unfold bh
  by_cases h : C.testBit u = true
  · rw [if_pos ⟨u, h1, h2, h3, h⟩, h]; rfl
  · rw [if_neg, Bool.eq_false_iff.mpr h]; · rfl
    rintro ⟨u', a, b, c, d⟩; rw [uq u' a b c d] at d; exact h d
variable {T : Atlas} {φ : ℕ → Label} {ad : ℕ → ℕ → Bool}
/-- a side has only two common neighbours -/
theorem two_nbr (N : Num T φ ad) (r : T.Regular) {y z b : ℕ} (hy : y ∈ Icc 1 25) (hz : z ∈ Icc 1 25) (hb : b ∈ Icc 1 25) (yz : ad y z = true) (yb : ad y b = true) (zb : ad z b = true) :
    φ b = T.turn (φ y) (φ z) ∨ φ b = T.turn (φ z) (φ y) := by
  rcases r.clique _ _ _ ((N.ad _ hy _ hz).1 yz) ((N.ad _ hz _ hb).1 zb) (r.rev ((N.ad _ hy _ hb).1 yb)) with t | t
  · exact .inl t.a.next.symm
  · exact .inr t.b.next.symm
theorem beh_one (N : Num T φ ad) (r : T.Regular) {x y z u u' : ℕ} (hx : x ∈ Icc 1 25) (hy : y ∈ Icc 1 25) (hz : z ∈ Icc 1 25) (yz : ad y z = true) (yx : ad y x = true) (zx : ad z x = true)
    (h : Beh ad x y z u) (h' : Beh ad x y z u') : u' = u := by
  have a := two_nbr N r hy hz hx yz yx zx
  have b := two_nbr N r hy hz h.1 yz h.2.2.1 h.2.2.2
  have c := two_nbr N r hy hz h'.1 yz h'.2.2.1 h'.2.2.2
  have n1 : φ u ≠ φ x := fun e => h.2.1 (N.inj _ h.1 _ hx e)
  have n2 : φ u' ≠ φ x := fun e => h'.2.1 (N.inj _ h'.1 _ hx e)
  refine N.inj _ h'.1 _ h.1 ?_
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
  · exact absurd (b.trans a.symm) n1
  · exact absurd (b.trans a.symm) n1
  · exact absurd (c.trans a.symm) n2
  · exact c.trans b.symm
  · exact c.trans b.symm
  · exact absurd (c.trans a.symm) n2
  · exact absurd (b.trans a.symm) n1
  · exact absurd (b.trans a.symm) n1
/-- **The sum of a lane that is a hull of a minimizer is below the threshold.** -/
theorem small {F : FTab} {w : Nat → Nat} {b : ℕ} (G : TabR F w C DT dl th h0 b) (H : Pls k p) (R : Row k q) (h07 : Known) {Y : Config} (hY : minimizes Y) (A : Faceted Y) (hT : T = A.atlas ∨ T = T25.Gen.flip A.atlas)
    (N : Num T φ fun x y => (ln (q x) l).testBit y) : ∑ x ∈ Icc 1 23, tot k l w p q x < F.b + ∑ x ∈ Icc 1 25, wL F.w (lab p l x) := by
  obtain ⟨r, -, -⟩ := tri_facts h07 hY A hT
  rw [G.tb]
  refine Nat.lt_of_not_le (rule_count G.rule h07 hY A hT N (lab p l) (fun x _ => lab_le H l x) (M := 2 ^ 25) (m := 2 ^ 19) (by decide) (by decide)
    (fun s => vl w (KY (rw' (Qf (ones k) p q) l) (ln (pc1 p) l) (ln (pc0 p) l) s.1 s.2.1 s.2.2)) (fun x y z ht hc => ?_) (tot_le H R w) G.wt G.th)
  obtain ⟨⟨hx, hy, hz⟩, -, -⟩ := mem_Tr.1 ht
  have ix := mem_Icc.1 hx; have iy := mem_Icc.1 hy; have iz := mem_Icc.1 hz
  simp only [clq, Bool.and_eq_true] at hc
  obtain ⟨⟨xy, xz⟩, yz⟩ := hc
  have sy {a b : ℕ} (ha : a ∈ Icc 1 25) (hb : b ∈ Icc 1 25) (h : (ln (q a) l).testBit b = true) : (ln (q b) l).testBit a = true := (N.ad _ hb _ ha).2 (r.rev ((N.ad _ ha _ hb).1 h))
  have yx := sy hx hy xy; have zx := sy hx hz xz; have zy := sy hy hz yz
  show vl w (KY _ _ _ x y z) = 0 ∨ ∃ t, vl w (KY _ _ _ x y z) = 2 ^ 25 + t ∧ t < 2 ^ 19 ∧ _
  by_cases h0 : KY (rw' (Qf (ones k) p q) l) (ln (pc1 p) l) (ln (pc0 p) l) x y z = 0 ∨ w (KY (rw' (Qf (ones k) p q) l) (ln (pc1 p) l) (ln (pc0 p) l) x y z) = 0
  · left; unfold vl; rw [if_pos h0]
  right
  refine ⟨8 * w (KY (rw' (Qf (ones k) p q) l) (ln (pc1 p) l) (ln (pc0 p) l) x y z), by unfold vl; rw [if_neg h0, show (2 : ℕ) ^ 25 = 33554432 by norm_num], by have := G.w16 (KY (rw' (Qf (ones k) p q) l) (ln (pc1 p) l) (ln (pc0 p) l) x y z); omega, fun u v t hu hv ht => ?_⟩
  -- the colour behind a side
  have cb {a b c u : ℕ} (ha : a ∈ Icc 1 25) (hb : b ∈ Icc 1 25) (hc : c ∈ Icc 1 25) (bc : (ln (q b) l).testBit c = true) (ba : (ln (q b) l).testBit a = true) (ca : (ln (q c) l).testBit a = true)
      (h : Beh (fun x y => (ln (q x) l).testBit y) a b c u) {X : ℕ} (hX : ∀ u, X.testBit u = true → 1 ≤ u ∧ u ≤ 25) :
      bh (rw' (Qf (ones k) p q) l b) (rw' (Qf (ones k) p q) l c) X a = (X.testBit u).toNat := by
    have ib := mem_Icc.1 hb; have ic := mem_Icc.1 hc
    have iu := mem_Icc.1 h.1
    refine bh_one h.2.1 ?_ ?_ fun u' h1 h2 h3 h4 => ?_
    · unfold rw'; rw [Qf_bit H (by omega) l iu.2]; exact h.2.2.1
    · unfold rw'; rw [Qf_bit H (by omega) l iu.2]; exact h.2.2.2
    · have iu' := hX u' h4
      unfold rw' at h2 h3; rw [Qf_bit H (by omega) l iu'.2] at h2 h3
      exact beh_one N r ha hb hc bc ba ca h ⟨mem_Icc.2 iu', h1, h2, h3⟩
  have X1 : ∀ u, (ln (pc1 p) l).testBit u = true → 1 ≤ u ∧ u ≤ 25 := pc1_le H l
  have X0 : ∀ u, (ln (pc0 p) l).testBit u = true → 1 ≤ u ∧ u ≤ 25 := pc0_le H l
  have D : ∀ {x}, x ≤ 25 → dg (rw' (Qf (ones k) p q) l x) = 4 * lab p l x := fun {x} h => Qf_dg H R (by omega) l
  have hv' : Beh (fun x y => (ln (q x) l).testBit y) y z x v := ⟨hv.1, hv.2.1, hv.2.2.2, hv.2.2.1⟩
  have ht' : Beh (fun x y => (ln (q x) l).testBit y) z y x t := ⟨ht.1, ht.2.1, ht.2.2.2, ht.2.2.1⟩
  have K : KY (rw' (Qf (ones k) p q) l) (ln (pc1 p) l) (ln (pc0 p) l) x y z = k3 (4 * lab p l x + cl (lab p l u)) (4 * lab p l y + cl (lab p l v)) (4 * lab p l z + cl (lab p l t)) := by
    unfold KY
    rw [D ix.2, D iy.2, D iz.2, cb hx hy hz yz yx zx hu X1, cb hx hy hz yz yx zx hu X0, cb hy hz hx zx zy xy hv' X1, cb hy hz hx zx zy xy hv' X0, cb hz hy hx yx yz xz ht' X1, cb hz hy hx yx yz xz ht' X0,
      ← col_ln H l u, ← col_ln H l v, ← col_ln H l t, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]
  have c4 : ∀ m, cl m < 4 := fun m => by unfold cl; split; decide; split; decide; split <;> decide
  have nm4 : ∀ a m, nm (4 * a + cl m) = a + 16 * cl m := fun a m => by unfold nm; have := c4 m; omega
  have d36 : ∀ a m, 4 * lab p l a + cl m < 36 := fun a m => by have := c4 m; have := lab_le H l a; omega
  obtain ⟨d0, d1, d2, h0', h1', h2', e, g⟩ := G.giv _ fun e => h0 (.inr e)
  rw [G.col _ (lab_le H l u), G.col _ (lab_le H l v), G.col _ (lab_le H l t), ← nm4, ← nm4, ← nm4]
  exact gives_perm (d36 _ _) (d36 _ _) (d36 _ _) h0' h1' h2' (K.symm.trans e.symm) g

/-! ## the theorem for the pool -/
/-- what the test uses about the triangulation: it belongs to a minimizer -/
def Rl (T : Atlas) : Prop := ∃ (Y : Config) (_ : minimizes Y) (A : Faceted Y), T = A.atlas ∨ T = T25.Gen.flip A.atlas
theorem sumQ_ok {R : Nat → Prop} {O : Nat} {q : Nat → Nat} {l1 l0 : Nat} {f : Nat → Nat → Nat → Nat → Nat → Nat} (h : ∀ c0 c1 c2 c3 c4, R (f c0 c1 c2 c3 c4)) :
    ∀ n c0 c1 c2 c3 c4, R (sumQ O q l1 l0 f n c0 c1 c2 c3 c4)
  | 0, _, _, _, _, _ => h _ _ _ _ _
  | n + 1, _, _, _, _, _ => sumQ_ok h n _ _ _ _ _
/-- the planes of the labels from four words -/
def pln (O : Nat) (r : Nat → Nat) (i : Nat) : Nat :=
  Nat.rec (dif (Nat.land (r 0) (Nat.mul 67108862 O)) (Nat.land (r 3) (Nat.mul 67108862 O))) (fun i _ => Nat.rec (dif (Nat.land (r 1) (Nat.mul 67108862 O)) (Nat.land (r 3) (Nat.mul 67108862 O))) (fun i _ =>
    Nat.rec (dif (Nat.land (r 2) (Nat.mul 67108862 O)) (Nat.land (r 3) (Nat.mul 67108862 O))) (fun i _ => Nat.land (r 3) (Nat.mul 67108862 O)) i) i) i
theorem fin_tab : ∀ u < 32, Nat.testBit 67108862 u = (decide (1 ≤ u) && decide (u ≤ 25)) := by decide +kernel
theorem bit_msk {X l u : Nat} (h : (ln (Nat.land X (Nat.mul 67108862 (ones k))) l).testBit u = true) : 1 ≤ u ∧ u ≤ 25 := by
  rw [bit_land, Bool.and_eq_true, ln_const (by decide)] at h
  have h2 := h.2
  split at h2
  · rw [fin_tab u (bit_lt h.1), Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at h2; exact h2
  · rw [Nat.zero_testBit] at h2; cases h2
theorem pln_ok (r : Nat → Nat) : Pls k (pln (ones k) r) := by
  have o : ∀ X, Ok k (Nat.land X (Nat.mul 67108862 (ones k))) := fun X => ok_landr _ (ok_const (by decide) k)
  refine ⟨fun i => ?_, fun i l u h => ?_, fun i l u hi h => ?_⟩
  · match i with
    | 0 | 1 | 2 => exact ok_dif (o _) _
    | i + 3 => exact o _
  · match i, h with
    | 0, h | 1, h | 2, h => 
      have h : (ln (dif _ _) l).testBit u = true := h
      rw [bit_dif, Bool.and_eq_true] at h; exact bit_msk h.1
    | i + 3, h => exact bit_msk h
  · have h : (ln (Nat.land (r 3) (Nat.mul 67108862 (ones k))) l).testBit u = true := h
    match i, hi with
    | 0, _ | 1, _ | 2, _ => show (ln (dif _ (Nat.land (r 3) (Nat.mul 67108862 (ones k)))) l).testBit u = false; rw [bit_dif, h]; simp
theorem fin_eq (k m : Nat) (T : FTab) (F : FF) : fin k m T F = sumQ (ones k) (fun x => Nat.land (F.q x) (Nat.mul 67108862 (ones k))) F.l1 F.l0
    (fun c0 c1 c2 c3 c4 => core (oneF (ones k)) (lookQ (ones k) k (Nat.shiftLeft 32 k) T.C) (ones k) m T (fun x => Nat.land (F.q x) (Nat.mul 67108862 (ones k))) F.u
      (pln (ones k) (T.rl (ones k) F.l1 F.l0 c4 c3 c2 c1 c0)) 23 0 0 0 0 0) 25 0 0 0 0 0 := rfl
/-- **A lane that is the triangulation of a minimizer survives the test of finished hulls.** -/
theorem fin_ok {F : FTab} {w : Nat → Nat} {b : ℕ} (G : TabR F w C DT dl th h0 b) (hk : k ≤ 16) (hC : TabOk k F.C (gv w)) (h07 : Known) (m : Nat) {P : FF} (hl : l < 2 ^ k) (hT : Rl T) (hF : Fin T (vf P l)) :
    (ln (fin k m F P) l).testBit 1 = true := by
  obtain ⟨Y, hY, A, hT⟩ := hT
  obtain ⟨φ, on, cl', adj, -, hu⟩ := hF
  have R : Row k fun x => Nat.land (P.q x) (Nat.mul 67108862 (ones k)) := ⟨fun x => ok_landr _ (ok_const (by decide) k), fun x l y h => bit_msk h⟩
  have bt : ∀ x y, x ∈ Icc 1 25 → y ∈ Icc 1 25 → (ln (Nat.land (P.q x) (Nat.mul 67108862 (ones k))) l).testBit y = (ln (P.q x) l).testBit y := fun x y hx hy => by
    have hy := mem_Icc.1 hy
    rw [bit_land, ln_const (by decide), if_pos hl, fin_tab y (by omega), decide_eq_true hy.1, decide_eq_true hy.2]; simp
  have N : Num T φ fun x y => (ln (Nat.land (P.q x) (Nat.mul 67108862 (ones k))) l).testBit y := by
    refine ⟨?_, fun x hx y hy => ?_⟩
    · have e : (Icc 1 25).image φ = univ := by
        ext v; simp only [mem_univ, iff_true]
        obtain ⟨x, hx, hv⟩ := on v
        exact mem_image.2 ⟨x, mem_Icc.2 hx, hv⟩
      have c := (Finset.card_image_iff (s := Icc 1 25) (f := φ)).1 (by rw [e]; simp)
      exact fun x hx y hy h => c hx hy h
    · show (ln (Nat.land (P.q x) (Nat.mul 67108862 (ones k))) l).testBit y = true ↔ _
      rw [bt x y hx hy]; exact (adj x y (mem_Icc.1 hx) (mem_Icc.1 hy)).symm
  rw [fin_eq]
  refine sumQ_ok (R := fun X => (ln X l).testBit 1 = true) (fun c0 c1 c2 c3 c4 => ?_) 25 0 0 0 0 0
  refine core_ok (pln_ok _) R hk hC G.w16 m ?_ hl G.bd (small G (pln_ok _) R h07 hY A hT N)
  have : ln P.u l = 67108862 := hu
  rw [this]; decide
end T25.Lane.Hl
#print axioms T25.Lane.Hl.fin_ok
