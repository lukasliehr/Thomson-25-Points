module
public import T25.LaneE1
/-! Lanes, part 1b: the number of elements in every lane. -/
@[expose] public section
namespace T25.Lane
/-- number of elements below `n` -/
def cn (y n : Nat) : Nat := ((List.range n).filter y.testBit).length
theorem cn_add (y a b : Nat) : cn y (a + b) = cn y a + cn (y >>> a) b := by
  unfold cn
  rw [List.range_add, List.filter_append, List.length_append, List.filter_map, List.length_map]
  congr 3
  funext i; exact (Nat.testBit_shiftRight ..).symm
theorem cn_mod (y a n : Nat) (h : a ≤ n) : cn (y % 2 ^ n) a = cn y a := by
  unfold cn
  congr 1
  apply List.filter_congr
  intro i hi
  rw [Nat.testBit_mod_two_pow, decide_eq_true (Nat.lt_of_lt_of_le (List.mem_range.1 hi) h), Bool.true_and]
theorem cn_succ (y n : Nat) (h : y.testBit n = false) : cn y (n + 1) = cn y n := by
  unfold cn
  rw [List.range_succ, List.filter_append, List.length_append]; simp [h]
/-- four bytes of a lane -/
theorem ln_byte (X l i : Nat) (hi : i < 4) : fd 8 X (4 * l + i) = (ln X l / 256 ^ i) % 256 := by
  unfold ln fd
  rw [show 8 * (4 * l + i) = 32 * l + 8 * i by omega, Nat.shiftRight_add]
  generalize X >>> (32 * l) = y
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> rw [Nat.shiftRight_eq_div_pow] <;> omega
theorem ln_bytes (X l : Nat) : ln X l = fd 8 X (4 * l) + 256 * fd 8 X (4 * l + 1) + 65536 * fd 8 X (4 * l + 2) + 16777216 * fd 8 X (4 * l + 3) := by
  have h0 := ln_byte X l 0 (by omega)
  have h1 := ln_byte X l 1 (by omega)
  have h2 := ln_byte X l 2 (by omega)
  have h3 := ln_byte X l 3 (by omega)
  have := ln_lt X l
  rw [Nat.add_zero] at h0
  rw [h0, h1, h2, h3]; omega
theorem byte_const {c : Nat} (hc : c < 2 ^ 32) (k l i : Nat) (hi : i < 4) :
    fd 8 (Nat.mul c (ones k)) (4 * l + i) = if l < 2 ^ k then (c / 256 ^ i) % 256 else 0 := by
  rw [ln_byte _ _ _ hi, ln_const hc]; split
  · rfl
  · simp
/-- a mask with four equal bytes -/
theorem byte_rep {c m : Nat} (hc : c < 2 ^ 32) (h : ∀ i, i < 4 → (c / 256 ^ i) % 256 = m) (k j : Nat) :
    fd 8 (Nat.mul c (ones k)) j = if j < 4 * 2 ^ k then m else 0 := by
  have h1 := byte_const hc k (j / 4) (j % 4) (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod, h _ (Nat.mod_lt _ (by decide))] at h1
  rw [h1]; congr 1; apply propext; omega
theorem pc_tab : ∀ x : Fin 256, (x.1 >>> 1) &&& 85 ≤ x.1 ∧
    (fun b : Nat => b / 16 ≤ 4 ∧ b % 16 ≤ 4 ∧ b / 16 + b % 16 = cn x.1 8) ((fun a : Nat => (a &&& 51) + ((a >>> 2) &&& 51)) (x.1 - ((x.1 >>> 1) &&& 85))) := by
  decide +kernel
/-- the first three steps: every byte holds its number of elements -/
theorem pc_bytes {k X : Nat} (h : Ok k X) : ∃ C, (∀ j, fd 8 C j = cn (fd 8 X j) 8) ∧
    pc (ones k) X = (fun d => Nat.land (Nat.add d (Nat.shiftRight d 16)) (Nat.mul 63 (ones k))) (Nat.add C (Nat.shiftRight C 8)) := by
  refine ⟨_, fun j => ?_, rfl⟩
  have m1 := byte_rep (c := 1431655765) (m := 85) (by decide) (by decide) k
  have m2 := byte_rep (c := 858993459) (m := 51) (by decide) (by decide) k
  have m3 := byte_rep (c := 252645135) (m := 15) (by decide) (by decide) k
  have hX : ∀ j, ¬ j < 4 * 2 ^ k → fd 8 X j = 0 := fun j hj => fd_of_lt (w := 8) (K := 4 * 2 ^ k) (by rw [← Nat.mul_assoc]; exact h) (Nat.not_lt.1 hj)
  have hT : ∀ j, _ := fun j => pc_tab ⟨fd 8 X j, fd_lt 8 X j⟩
  -- step 1
  generalize eA : Nat.sub X (Nat.land (Nat.shiftRight X 1) (Nat.mul 1431655765 (ones k))) = A
  have hA : ∀ j, fd 8 A j = fd 8 X j - ((fd 8 X j >>> 1) &&& 85) := by
    have hs : ∀ j, fd 8 (Nat.land (Nat.shiftRight X 1) (Nat.mul 1431655765 (ones k))) j = (fd 8 X j >>> 1) &&& 85 := fun j => by
      refine (fd_shr (w := 8) (i := 1) (by omega) (fun l => by rw [m1]; split <;> decide) X j).trans ?_
      rw [m1]; split
      · rfl
      · rename_i hj; rw [hX j hj]; rfl
    intro j
    rw [← eA]
    refine (fd_sub (w := 8) (by omega) (fun l => ?_) j).trans ?_
    · rw [hs]; exact (hT l).1
    · rw [hs]
  -- step 2
  generalize eB : Nat.add (Nat.land A (Nat.mul 858993459 (ones k))) (Nat.land (Nat.shiftRight A 2) (Nat.mul 858993459 (ones k))) = B
  have hA' : ∀ j, ¬ j < 4 * 2 ^ k → fd 8 A j = 0 := fun j hj => by rw [hA, hX j hj]; rfl
  have hB : ∀ j, fd 8 B j = (fd 8 A j &&& 51) + ((fd 8 A j >>> 2) &&& 51) := by
    have h1 : ∀ j, fd 8 (Nat.land A (Nat.mul 858993459 (ones k))) j = fd 8 A j &&& 51 := fun j => by
      refine (fd_land 8 _ _ j).trans ?_
      rw [m2]; split
      · rfl
      · rename_i hj; rw [hA' j hj]; rfl
    have h2 : ∀ j, fd 8 (Nat.land (Nat.shiftRight A 2) (Nat.mul 858993459 (ones k))) j = (fd 8 A j >>> 2) &&& 51 := fun j => by
      refine (fd_shr (w := 8) (i := 2) (by omega) (fun l => by rw [m2]; split <;> decide) A j).trans ?_
      rw [m2]; split
      · rfl
      · rename_i hj; rw [hA' j hj]; rfl
    intro j
    rw [← eB]
    refine (fd_add (w := 8) (fun l => ?_) j).trans ?_
    · rw [h1, h2]
      have a1 : fd 8 A l &&& 51 ≤ 51 := Nat.and_le_right
      have a2 : (fd 8 A l >>> 2) &&& 51 ≤ 51 := Nat.and_le_right
      omega
    · rw [h1, h2]
  have hB' : ∀ j, fd 8 B j / 16 ≤ 4 ∧ fd 8 B j % 16 ≤ 4 ∧ fd 8 B j / 16 + fd 8 B j % 16 = cn (fd 8 X j) 8 := fun j => by
    rw [hB, hA]; exact (hT j).2
  -- step 3
  have hS : ∀ j, fd 8 (Nat.shiftRight B 4) j = fd 8 B j / 16 + (fd 8 B (j + 1) % 16) * 16 := fun j => by
    refine (fd_shr' (w := 8) (i := 4) (by omega) B j).trans ?_
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; rfl
  show fd 8 (Nat.land (Nat.add B (Nat.shiftRight B 4)) (Nat.mul 252645135 (ones k))) j = _
  refine (fd_land 8 _ _ j).trans ?_
  have hD : fd 8 (Nat.add B (Nat.shiftRight B 4)) j = fd 8 B j + (fd 8 B j / 16 + (fd 8 B (j + 1) % 16) * 16) := by
    refine (fd_add (w := 8) (fun l => ?_) j).trans ?_
    · rw [hS]; have := hB' l; have := hB' (l + 1); omega
    · rw [hS]
  rw [hD, m3]
  have q := hB' j
  split
  · rw [show 15 = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, ← q.2.2]; omega
  · rename_i hj
    rw [Nat.and_zero, hX j hj]; rfl
theorem pc_lane {k X : Nat} (h : Ok k X) (l : Nat) : ln (pc (ones k) X) l = cn (ln X l) 32 := by
  obtain ⟨C, hC, e⟩ := pc_bytes h
  have hX : ∀ j, ¬ j < 4 * 2 ^ k → fd 8 C j = 0 := fun j hj => by
    rw [hC, fd_of_lt (w := 8) (K := 4 * 2 ^ k) (by rw [← Nat.mul_assoc]; exact h) (Nat.not_lt.1 hj)]; rfl
  have hC8 : ∀ j, fd 8 C j ≤ 8 := fun j => by
    rw [hC]; exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq (List.length_range ..))
  rw [e]
  generalize eD : Nat.add C (Nat.shiftRight C 8) = D
  have hD : ∀ j, fd 8 D j = fd 8 C j + fd 8 C (j + 1) := fun j => by
    have hs : ∀ j, fd 8 (Nat.shiftRight C 8) j = fd 8 C (j + 1) := fun j => fd_down 8 C 1 j
    rw [← eD]
    refine (fd_add (w := 8) (fun l => ?_) j).trans ?_
    · rw [hs]; have := hC8 l; have := hC8 (l + 1); omega
    · rw [hs]
  have hE : ∀ j, fd 8 (Nat.add D (Nat.shiftRight D 16)) j = fd 8 D j + fd 8 D (j + 2) := fun j => by
    have hs : ∀ j, fd 8 (Nat.shiftRight D 16) j = fd 8 D (j + 2) := fun j => fd_down 8 D 2 j
    refine (fd_add (w := 8) (fun l => ?_) j).trans ?_
    · rw [hs, hD, hD]; have := hC8 l; have := hC8 (l + 1); have := hC8 (l + 2); have := hC8 (l + 2 + 1); omega
    · rw [hs]
  show ln (Nat.land (Nat.add D (Nat.shiftRight D 16)) (Nat.mul 63 (ones k))) l = _
  have r : ∀ i, i < 4 → fd 8 (Nat.land (Nat.add D (Nat.shiftRight D 16)) (Nat.mul 63 (ones k))) (4 * l + i) =
      (fd 8 D (4 * l + i) + fd 8 D (4 * l + i + 2)) &&& (if l < 2 ^ k then (63 / 256 ^ i) % 256 else 0) := fun i hi => by
    refine (fd_land 8 _ _ _).trans ?_
    rw [hE, byte_const (by decide) k l i hi]
  have r0 := r 0 (by omega)
  rw [Nat.add_zero] at r0
  rw [ln_bytes, r0, r 1 (by omega), r 2 (by omega), r 3 (by omega), hD, hD]
  have c0 := hC (4 * l)
  have c1 := hC (4 * l + 1)
  have c2 := hC (4 * l + 2)
  have c3 := hC (4 * l + 3)
  have b0 := ln_byte X l 0 (by omega)
  have b1 := ln_byte X l 1 (by omega)
  have b2 := ln_byte X l 2 (by omega)
  have b3 := ln_byte X l 3 (by omega)
  have s : cn (ln X l) 32 = fd 8 C (4 * l) + fd 8 C (4 * l + 1) + fd 8 C (4 * l + 2) + fd 8 C (4 * l + 3) := by
    rw [Nat.add_zero] at b0
    rw [c0, c1, c2, c3, b0, b1, b2, b3, show (256 : Nat) = 2 ^ 8 by rfl, cn_mod _ _ _ (Nat.le_refl _), cn_mod _ _ _ (Nat.le_refl _), cn_mod _ _ _ (Nat.le_refl _), cn_mod _ _ _ (Nat.le_refl _),
      show 32 = 8 + (8 + (8 + 8)) by rfl, cn_add, cn_add, cn_add]
    simp [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.add_assoc]
  rw [s]
  have := hC8 (4 * l); have := hC8 (4 * l + 1); have := hC8 (4 * l + 2); have := hC8 (4 * l + 3)
  by_cases hl : l < 2 ^ k
  · rw [if_pos hl, if_pos hl, if_pos hl, if_pos hl, show 63 / 256 ^ 0 % 256 = 2 ^ 6 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
      show 63 / 256 ^ 1 % 256 = 0 by rfl, show 63 / 256 ^ 2 % 256 = 0 by rfl, show 63 / 256 ^ 3 % 256 = 0 by rfl]
    simp only [Nat.and_zero, Nat.add_assoc, Nat.reduceAdd]
    omega
  · rw [if_neg hl, if_neg hl, if_neg hl, if_neg hl]
    simp only [Nat.and_zero]
    rw [hX _ (by omega), hX _ (by omega), hX _ (by omega), hX _ (by omega)]
/-- also for 32 labels -/
theorem ln_pc' {k X : Nat} (h : Ok k X) (l : Nat) : ln (pc (ones k) X) l = ((List.range 32).filter (ln X l).testBit).length := pc_lane h l
theorem ln_pc {k X : Nat} (h : Ok k X) (h' : Lo X) (l : Nat) : ln (pc (ones k) X) l = ((List.range 31).filter (ln X l).testBit).length := by
  rw [pc_lane h]; exact cn_succ _ _ (lo_iff.1 h' l)
theorem pc_le {k X : Nat} (h : Ok k X) (l : Nat) : ln (pc (ones k) X) l ≤ 32 := by
  rw [pc_lane h]; exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq (List.length_range ..))
theorem ok_pc (k X : Nat) : Ok k (pc (ones k) X) := ok_landr _ (ok_const (by decide) k)
theorem lo_pc {k X : Nat} (h : Ok k X) : Lo (pc (ones k) X) := lo_of_le (pc_le h) (by decide)
end T25.Lane
