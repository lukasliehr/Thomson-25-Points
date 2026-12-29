import T25.EndX
import T25.BallNear

/-! # The end ball as a goal of leaves

`end_tab`: a minimizer at a distance at most .0329 from the table of the critical configuration is a copy of it. `goal`: a ball in the image of this ball
under a relabelling and an isometry is a goal of the leaves of every table. -/

namespace T25.EndX
open CAP T25.Ref T25.Ref.Cert T25.Ref.Cell Finset

theorem e_le : z.e ≤ 1000000 := by decide +kernel

theorem end_tab (sep : Start.Sep) {p : PN} (h : Critical p) {Y : Config} (hY : minimizes Y)
    (hm : mass (Y - tabC CmpXpolish009.tab) ≤ (((3290 : ℕ) : ℝ) / 100000) ^ 2) : Congruent Y (conf p) := by
  have img := Target.image_mass image (Target.enc_of_close (D := CmpXpolish009.tab) fun i => tab_close (CmpXpolish009.ok.unit i))
  set O := Target.iso (Target.orth image)
  set π := Target.permE image
  have e1 : mass (O ∘ Y ∘ π - O ∘ tabC CmpXpolish009.tab ∘ π) = mass (Y - tabC CmpXpolish009.tab) := by
    unfold mass
    rw [← Equiv.sum_comp π fun i => ‖(Y - tabC CmpXpolish009.tab) i‖ ^ 2]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply, Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map]
  rw [Start.mass_comm] at img
  have t := Target.mass_triangle (by positivity) (by positivity) (e1.trans_le hm) img
  rw [sub_add_sub_cancel] at t
  have he : ((z.e : ℕ) : ℝ) ≤ (1000000 : ℕ) := Nat.cast_le.mpr e_le
  have b : (((3290 : ℕ) : ℝ) / 100000 + (z.e : ℝ) / 2 ^ 34) ^ 2 ≤ ((1197368162 : ℕ) : ℝ) / 2 ^ 40 := by
    have l : (((3290 : ℕ) : ℝ) / 100000 + (z.e : ℝ) / 2 ^ 34) ≤ 3290 / 100000 + 1000000 / 2 ^ 34 := by
      push_cast at he ⊢; gcongr
    refine (pow_le_pow_left₀ (by positivity) l 2).trans ?_
    norm_num
  have c := end_ball sep h (Glue.minimizes_iso (minimizes_perm hY π) O) (t.trans b)
  exact congruent_perm π (Glue.congruent_iso O c)

/-- The goal of a leaf: `w` maps the table of the critical configuration to the centre `C`. -/
theorem goalN (sep : Start.Sep) {w : Target.Cert} {C Q : ℕ} (h : Target.imageK w CmpXpolish009.tab.x C = true) (hr : Target.radiusK w Q 3290 = true) : Start.GoalN C Q :=
  Start.goalN_end CmpXpolish009.ok.unit (fun _ cr _ hY hm => end_tab sep cr hY hm) h hr
end T25.EndX
#print axioms T25.EndX.goalN
