import T25.CpShell
import T25.CpFarK

/-! **Copies at distance up to `3 / 4`**: the inequality of a copy, for shells beyond the radius `.35`. -/

namespace T25.Ref.Cell
open Finset CAP T25.Pd T25.Start T25.Ref.Cert
variable {n : ℕ} {T : Tabs n} {t : Fin n}

theorem copyC_tabL {c q dn : ℕ} (hc : Nat.ble (ssq (Start.dl (T.D t).x c) 75) (Nat.mul dn dn) = true) {s : Fin n} {z : Target.Cert} {C Q : ℕ}
    (h : Target.imageK z (T.D s).x C = true) (hq : nearL (T.r t) (T.r s) c C q (Nat.add dn 5) z.e Q = true) : CopyC T t c q C Q := by
  intro Y hY hh hn
  have cen := cen_sum (T.unit t) hc
  rw [inB_eq] at cen
  have img := Target.image_mass h (Target.enc_of_close (D := T.D s) fun i => tab_close (T.unit s i))
  set P : Config := Target.iso (Target.orth h) ∘ tabC (T.D s) ∘ Target.permE h with hP
  have uX : ∀ s i, ‖T.X s i‖ = 1 := fun s i => tab_unit (T.unit s i)
  have uP : ∀ i, ‖P i‖ = 1 := fun i => by rw [hP]; simp only [Function.comp_apply, LinearIsometryEquiv.norm_map]; exact uX s _
  have q1 := bt hq
  have q0 := bt q1.1
  have q2 := bt q0.1
  have q4 := nb q0.2
  have q3 := nb q1.2
  have n1 := nb q2.1
  have n2 := nb q2.2
  simp only [Nat.add_eq, Nat.mul_eq] at q3 n1
  have q3 : (((T.r t * T.r t * 1099511627776 + (2000000000000 * (dn + 5 + z.e) + Q * 10000000000) : ℕ)) : ℝ) ≤
    ((q * 10000000000 + T.r s * T.r s * 1099511627776 : ℕ) : ℝ) := Nat.cast_le.mpr q3
  have n1 : ((dn + 5 : ℕ) : ℝ) ≤ (67108864 : ℕ) := Nat.cast_le.mpr n1
  have n2 : ((z.e : ℕ) : ℝ) ≤ (67108864 : ℕ) := Nat.cast_le.mpr n2
  push_cast at q3 n1 n2
  set d1 : ℝ := ((dn : ℝ) + 5) / 2 ^ 34 with e1
  set d2 : ℝ := (z.e : ℝ) / 2 ^ 34 with e2
  have p1 : 0 ≤ d1 := by positivity
  have p2 : 0 ≤ d2 := by positivity
  have l1 : d1 ≤ 1 / 16 := by rw [e1, div_le_iff₀ (by positivity)]; norm_num; linarith
  have l2 : d2 ≤ 1 / 16 := by rw [e2, div_le_iff₀ (by positivity)]; norm_num; linarith
  -- the centre of the ball
  have h7 : mass (Y - T.X t) ≤ (71 / 100 : ℝ) ^ 2 := hh.trans (by norm_num)
  have a1 := mass_shift (Y := Y) p1 cen (by norm_num) h7
  -- the copy
  have w0 : mass (rc c - rc C) ≤ (3 / 4 : ℝ) ^ 2 := by
    have k : ∀ r ∈ range 75, (yc (rc c) r - (kz c r : ℝ) / 2 ^ 20) ^ 2 = 0 := by
      refine (sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg _).mp ?_
      rw [inB_eq, sub_self]; simp [mass]
    rw [← inB_eq]
    have e : ∑ r ∈ range 75, (yc (rc c) r - (kz C r : ℝ) / 2 ^ 20) ^ 2 = ((cpW c C : ℕ) : ℝ) / 2 ^ 40 := by
      unfold cpW
      rw [ssq_eq, sum_div]
      refine sum_congr rfl fun r hr => ?_
      rw [sub_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp (k r hr))]
      have : (Int.sub (lz C r) (lz c r) : ℤ) = kz C r - kz c r := rfl
      rw [this]; push_cast; ring
    rw [e, div_le_iff₀ (by positivity)]
    have : ((cpW c C : ℕ) : ℝ) ≤ (618475290624 : ℕ) := Nat.cast_le.mpr q4
    refine this.trans ?_
    norm_num
  have cen' : mass (T.X t - rc c) ≤ d1 ^ 2 := cen
  have b0 : mass (Y - rc C) ≤ (71 / 100 + d1 + 3 / 4) ^ 2 := by
    have u1 := Target.mass_triangle (by norm_num) p1 h7 cen'
    rw [sub_add_sub_cancel] at u1
    have u2 := Target.mass_triangle (by positivity) (by norm_num) u1 w0
    rwa [sub_add_sub_cancel] at u2
  have a2 := mass_shift p2 img (by positivity) b0
  -- the nearest table
  have a3 := hn s (Target.permE h).symm (Target.iso (Target.orth h)).symm
  have e3 : mass ((Target.iso (Target.orth h)).symm ∘ Y ∘ (Target.permE h).symm - T.X s) = mass (Y - P) := by
    unfold mass
    rw [← (Target.permE h).symm.sum_comp fun i => ‖(Y - P) i‖ ^ 2]
    refine sum_congr rfl fun i _ => ?_
    rw [← (Target.iso (Target.orth h)).norm_map]
    simp only [hP, Pi.sub_apply, Function.comp_apply, map_sub, LinearIsometryEquiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  rw [e3] at a3
  unfold Pwr
  rw [inB_eq, inB_eq]
  have e4 : T.R t - T.R s + 25 / 8 * (d1 + d2) ≤ q / 2 ^ 40 - Q / 2 ^ 40 := by
    unfold Tabs.R
    rw [e1, e2]
    have := div_le_div_of_nonneg_right q3 (by positivity : (0 : ℝ) ≤ 10000000000 * 2 ^ 40)
    refine le_of_sub_nonneg ((sub_nonneg.mpr this).trans (le_of_eq ?_))
    ring
  have l3 : d1 ≤ 1 / 200 := by rw [e1, div_le_iff₀ (by positivity)]; norm_num; linarith
  have l4 : d2 ≤ 1 / 200 := by rw [e2, div_le_iff₀ (by positivity)]; norm_num; linarith
  have m1 : 2 * (71 / 100) * d1 + d1 ^ 2 ≤ 25 / 8 * d1 := by
    have := mul_le_mul_of_nonneg_right l3 p1
    rw [pow_two]; linarith
  have m2 : 2 * (71 / 100 + d1 + 3 / 4) * d2 + d2 ^ 2 ≤ 25 / 8 * d2 := by
    have a := mul_le_mul_of_nonneg_right l3 p2
    have b := mul_le_mul_of_nonneg_right l4 p2
    have e : 2 * (71 / 100 + d1 + 3 / 4) * d2 + d2 ^ 2 = 73 / 25 * d2 + 2 * (d1 * d2) + d2 * d2 := by ring
    rw [e]; linarith
  change mass (Y - T.X t) - _ ≤ _ at a3
  change mass (Y - rc c) ≤ mass (Y - T.X t) + _ + _ at a1
  linarith
end T25.Ref.Cell
#print axioms T25.Ref.Cell.copyC_tabL
