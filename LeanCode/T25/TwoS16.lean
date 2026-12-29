import T25.TwoPart
import T25.TwoStep
import T25.TwoS19
import T25.TwoNA0
import T25.TwoNA1
import T25.TwoNA2
import T25.TwoNA3
import T25.TwoNA4
import T25.TwoNA5
import T25.TwoNA6
import T25.TwoNA7
import T25.TwoNA8
import T25.TwoNA9
import T25.TwoNA10
import T25.TwoNA11
import T25.TwoNA12
import T25.TwoNA13
import T25.TwoNA14

/-! S16: three points in a supporting plane do not have three distances of at least 0.94. -/
noncomputable section
namespace T25.Two
open Finset
open scoped RealInnerProductSpace

/-- Three points of the sphere in a plane at the height `d`. -/
theorem sides_le {n p q r : V} {d : ℝ} (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (np : ⟪n, p⟫ = d) (nq : ⟪n, q⟫ = d) (nr : ⟪n, r⟫ = d) :
    ‖p - q‖^2 + ‖q - r‖^2 + ‖r - p‖^2 ≤ 9 - 9 * d^2 := by
  have h := sq_nonneg ‖p + q + r - (3 * d) • n‖
  rw [norm_sub_sq_real, norm_add_sq_real, norm_add_sq_real, inner_add_left, inner_smul_right, inner_add_left, inner_add_left,
    norm_smul, hn, hp, hq, hr, Real.norm_eq_abs, mul_one, sq_abs, real_inner_comm n p, real_inner_comm n q, real_inner_comm n r,
    np, nq, nr] at h
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, hp, hq, hr, real_inner_comm p r]
  linarith

theorem sA1 : stepOK nodeA1 nodeA0 (57/100) (94/100) (1717/200000) (43452775700634 / 2^60) (13463) 1024 1604 (19210) 1024 1604 = true := by
  decide +kernel

theorem sA2 : stepOK nodeA2 nodeA1 (57/100) (94/100) (7677/1000000) (35926087683704 / 2^60) (8031) 1024 1622 (13463) 1024 1604 = true := by
  decide +kernel

theorem sA3 : stepOK nodeA3 nodeA2 (57/100) (94/100) (1959/250000) (35926087683704 / 2^60) (2944) 1024 1640 (8031) 1024 1622 = true := by
  decide +kernel

theorem sA4 : stepOK nodeA4 nodeA3 (57/100) (94/100) (7649/1000000) (34164518637766 / 2^60) (1249) 1024 1658 (2944) 1024 1640 = true := by
  decide +kernel

theorem sA5 : stepOK nodeA5 nodeA4 (57/100) (94/100) (5989/1000000) (20574258398088 / 2^60) (853) 1024 1676 (1249) 1024 1658 = true := by
  decide +kernel

theorem sA6 : stepOK nodeA6 nodeA5 (57/100) (94/100) (393/100000) (8667777266341 / 2^60) (1859) 1024 1690 (853) 1024 1676 = true := by
  decide +kernel

theorem sA7 : stepOK nodeA7 nodeA6 (57/100) (94/100) (3109/1000000) (7288919443286 / 2^60) (2047) 1024 1700 (1859) 1024 1690 = true := by
  decide +kernel

theorem sA8 : stepOK nodeA8 nodeA7 (57/100) (94/100) (361/100000) (7288919443286 / 2^60) (1182) 1024 1707 (2047) 1024 1700 = true := by
  decide +kernel

theorem sA9 : stepOK nodeA9 nodeA8 (57/100) (94/100) (2121/500000) (10137049402314 / 2^60) (165) 1024 1716 (1182) 1024 1707 = true := by
  decide +kernel

theorem sA10 : stepOK nodeA10 nodeA9 (57/100) (94/100) (463/125000) (10137049402314 / 2^60) (607) 1024 1727 (165) 1024 1716 = true := by
  decide +kernel

theorem sA11 : stepOK nodeA11 nodeA10 (57/100) (94/100) (853/200000) (10244836078720 / 2^60) (410) 1024 1737 (607) 1024 1727 = true := by
  decide +kernel

theorem sA12 : stepOK nodeA12 nodeA11 (57/100) (94/100) (3221/1000000) (7178241820056 / 2^60) (809) 1024 1748 (410) 1024 1737 = true := by
  decide +kernel

theorem sA13 : stepOK nodeA13 nodeA12 (57/100) (94/100) (3583/1000000) (7178241820056 / 2^60) (107) 1024 1757 (809) 1024 1748 = true := by
  decide +kernel

theorem sA14 : stepOK nodeA14 nodeA13 (57/100) (94/100) (2621/1000000) (4035288113421 / 2^60) (744) 1024 1766 (107) 1024 1757 = true := by
  decide +kernel

theorem s16 (h7 : S07) : S16 := by
  intro Y hY n d hn top i j k ij jk ki ni nj nk
  by_contra no
  push Not at no
  obtain ⟨c1, c2, c3⟩ := no
  obtain ⟨hU, sp⟩ := h7 Y hY
  have hy := hY.1.2
  have sep : ∀ i j, i ≠ j → ((57/100 : ℚ) : ℝ) ≤ ‖Y i - Y j‖ := fun i j h => by
    have := (sp i j h).le; rw [chord] at this; push_cast; norm_num at this ⊢; exact this
  obtain ⟨l, hl⟩ := s19 h7 Y hY n hn
  have d0 : 0.80 < d := hl.trans_le (top l)
  have d1 : d ≤ 0.84 := by
    have h := sides_le hn (hy i) (hy j) (hy k) ni nj nk
    rw [chord] at c1 c2 c3
    have := pow_le_pow_left₀ (by norm_num) c1 2
    have := pow_le_pow_left₀ (by norm_num) c2 2
    have := pow_le_pow_left₀ (by norm_num) c3 2
    nlinarith
  set a : Fin 3 → Label := ![i, j, k] with ha
  have inj : Function.Injective a := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  have ht : ∀ x, ⟪n, Y (a x)⟫ = d := fun x => by fin_cases x <;> simp [ha, ni, nj, nk]
  have side : ∀ x, ((94/100 : ℚ) : ℝ) ≤ ‖Y (a x) - Y (a (x+1))‖ := fun x => by
    rw [chord] at c1 c2 c3
    push_cast
    fin_cases x <;> [skip; skip; skip] <;> simp [ha] <;> linarith
  have S := @step Y hY hU.le (57/100) sep n hn a inj d top ht (94/100)
  rcases le_total d (nodeA1.h / nodeA1.N) with u1 | l1
  · refine S side (Upto.ok ((((((Upto.start nodeA1_p0).step nodeA1_p1).step nodeA1_p2).step nodeA1_p3).step nodeA1_p4).step nodeA1_p5) (by decide +kernel)) (Upto.ok ((((((Upto.start nodeA0_p0).step nodeA0_p1).step nodeA0_p2).step nodeA0_p3).step nodeA0_p4).step nodeA0_p5) (by decide +kernel)) nodeA1_side nodeA0_side sA1 ?_ u1
    rw [show nodeA0.h = 336 from rfl, show nodeA0.N = 420 from rfl]; norm_num at d0 ⊢; linarith
  rcases le_total d (nodeA2.h / nodeA2.N) with u2 | l2
  · exact S side (Upto.ok ((((((Upto.start nodeA2_p0).step nodeA2_p1).step nodeA2_p2).step nodeA2_p3).step nodeA2_p4).step nodeA2_p5) (by decide +kernel)) (Upto.ok ((((((Upto.start nodeA1_p0).step nodeA1_p1).step nodeA1_p2).step nodeA1_p3).step nodeA1_p4).step nodeA1_p5) (by decide +kernel)) nodeA2_side nodeA1_side sA2 l1 u2
  rcases le_total d (nodeA3.h / nodeA3.N) with u3 | l3
  · exact S side (Upto.ok ((((((Upto.start nodeA3_p0).step nodeA3_p1).step nodeA3_p2).step nodeA3_p3).step nodeA3_p4).step nodeA3_p5) (by decide +kernel)) (Upto.ok ((((((Upto.start nodeA2_p0).step nodeA2_p1).step nodeA2_p2).step nodeA2_p3).step nodeA2_p4).step nodeA2_p5) (by decide +kernel)) nodeA3_side nodeA2_side sA3 l2 u3
  rcases le_total d (nodeA4.h / nodeA4.N) with u4 | l4
  · exact S side (Upto.ok ((((((Upto.start nodeA4_p0).step nodeA4_p1).step nodeA4_p2).step nodeA4_p3).step nodeA4_p4).step nodeA4_p5) (by decide +kernel)) (Upto.ok ((((((Upto.start nodeA3_p0).step nodeA3_p1).step nodeA3_p2).step nodeA3_p3).step nodeA3_p4).step nodeA3_p5) (by decide +kernel)) nodeA4_side nodeA3_side sA4 l3 u4
  rcases le_total d (nodeA5.h / nodeA5.N) with u5 | l5
  · exact S side (Upto.ok ((((((Upto.start nodeA5_p0).step nodeA5_p1).step nodeA5_p2).step nodeA5_p3).step nodeA5_p4).step nodeA5_p5) (by decide +kernel)) (Upto.ok ((((((Upto.start nodeA4_p0).step nodeA4_p1).step nodeA4_p2).step nodeA4_p3).step nodeA4_p4).step nodeA4_p5) (by decide +kernel)) nodeA5_side nodeA4_side sA5 l4 u5
  rcases le_total d (nodeA6.h / nodeA6.N) with u6 | l6
  · exact S side (Upto.ok ((((((Upto.start nodeA6_p0).step nodeA6_p1).step nodeA6_p2).step nodeA6_p3).step nodeA6_p4).step nodeA6_p5) (by decide +kernel)) (Upto.ok ((((((Upto.start nodeA5_p0).step nodeA5_p1).step nodeA5_p2).step nodeA5_p3).step nodeA5_p4).step nodeA5_p5) (by decide +kernel)) nodeA6_side nodeA5_side sA6 l5 u6
  rcases le_total d (nodeA7.h / nodeA7.N) with u7 | l7
  · exact S side (Upto.ok ((((((Upto.start nodeA7_p0).step nodeA7_p1).step nodeA7_p2).step nodeA7_p3).step nodeA7_p4).step nodeA7_p5) (by decide +kernel)) (Upto.ok ((((((Upto.start nodeA6_p0).step nodeA6_p1).step nodeA6_p2).step nodeA6_p3).step nodeA6_p4).step nodeA6_p5) (by decide +kernel)) nodeA7_side nodeA6_side sA7 l6 u7
  rcases le_total d (nodeA8.h / nodeA8.N) with u8 | l8
  · exact S side (Upto.ok (((((((Upto.start nodeA8_p0).step nodeA8_p1).step nodeA8_p2).step nodeA8_p3).step nodeA8_p4).step nodeA8_p5).step nodeA8_p6) (by decide +kernel)) (Upto.ok ((((((Upto.start nodeA7_p0).step nodeA7_p1).step nodeA7_p2).step nodeA7_p3).step nodeA7_p4).step nodeA7_p5) (by decide +kernel)) nodeA8_side nodeA7_side sA8 l7 u8
  rcases le_total d (nodeA9.h / nodeA9.N) with u9 | l9
  · exact S side (Upto.ok (((((((Upto.start nodeA9_p0).step nodeA9_p1).step nodeA9_p2).step nodeA9_p3).step nodeA9_p4).step nodeA9_p5).step nodeA9_p6) (by decide +kernel)) (Upto.ok (((((((Upto.start nodeA8_p0).step nodeA8_p1).step nodeA8_p2).step nodeA8_p3).step nodeA8_p4).step nodeA8_p5).step nodeA8_p6) (by decide +kernel)) nodeA9_side nodeA8_side sA9 l8 u9
  rcases le_total d (nodeA10.h / nodeA10.N) with u10 | l10
  · exact S side (Upto.ok (((((((Upto.start nodeA10_p0).step nodeA10_p1).step nodeA10_p2).step nodeA10_p3).step nodeA10_p4).step nodeA10_p5).step nodeA10_p6) (by decide +kernel)) (Upto.ok (((((((Upto.start nodeA9_p0).step nodeA9_p1).step nodeA9_p2).step nodeA9_p3).step nodeA9_p4).step nodeA9_p5).step nodeA9_p6) (by decide +kernel)) nodeA10_side nodeA9_side sA10 l9 u10
  rcases le_total d (nodeA11.h / nodeA11.N) with u11 | l11
  · exact S side (Upto.ok ((((((Upto.start nodeA11_p0).step nodeA11_p1).step nodeA11_p2).step nodeA11_p3).step nodeA11_p4).step nodeA11_p5) (by decide +kernel)) (Upto.ok (((((((Upto.start nodeA10_p0).step nodeA10_p1).step nodeA10_p2).step nodeA10_p3).step nodeA10_p4).step nodeA10_p5).step nodeA10_p6) (by decide +kernel)) nodeA11_side nodeA10_side sA11 l10 u11
  rcases le_total d (nodeA12.h / nodeA12.N) with u12 | l12
  · exact S side (Upto.ok (((((((Upto.start nodeA12_p0).step nodeA12_p1).step nodeA12_p2).step nodeA12_p3).step nodeA12_p4).step nodeA12_p5).step nodeA12_p6) (by decide +kernel)) (Upto.ok ((((((Upto.start nodeA11_p0).step nodeA11_p1).step nodeA11_p2).step nodeA11_p3).step nodeA11_p4).step nodeA11_p5) (by decide +kernel)) nodeA12_side nodeA11_side sA12 l11 u12
  rcases le_total d (nodeA13.h / nodeA13.N) with u13 | l13
  · exact S side (Upto.ok (((((((Upto.start nodeA13_p0).step nodeA13_p1).step nodeA13_p2).step nodeA13_p3).step nodeA13_p4).step nodeA13_p5).step nodeA13_p6) (by decide +kernel)) (Upto.ok (((((((Upto.start nodeA12_p0).step nodeA12_p1).step nodeA12_p2).step nodeA12_p3).step nodeA12_p4).step nodeA12_p5).step nodeA12_p6) (by decide +kernel)) nodeA13_side nodeA12_side sA13 l12 u13
  refine S side (Upto.ok ((((((Upto.start nodeA14_p0).step nodeA14_p1).step nodeA14_p2).step nodeA14_p3).step nodeA14_p4).step nodeA14_p5) (by decide +kernel)) (Upto.ok (((((((Upto.start nodeA13_p0).step nodeA13_p1).step nodeA13_p2).step nodeA13_p3).step nodeA13_p4).step nodeA13_p5).step nodeA13_p6) (by decide +kernel)) nodeA14_side nodeA13_side sA14 l13 (d1.trans ?_)
  rw [show nodeA14.h = 5555 from rfl, show nodeA14.N = 6613 from rfl]; norm_num

end T25.Two
