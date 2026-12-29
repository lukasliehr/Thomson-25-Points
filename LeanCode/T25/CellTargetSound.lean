import T25.CellTargetGeom
import T25.CellTargetCoord
import T25.RefKind
import T25.BallGlue
import T25.CellRegS
namespace T25.Ref.Cell.Target
open Finset CAP Ref.Cert Glue
open scoped RealInnerProductSpace
noncomputable section
variable {z : Cert} {X C q : Nat} {Y U : Config}
theorem image_mass (h : imageK z X C = true) (enc : Enc X U) :
    mass (rc C - iso (orth h) ∘ U ∘ permE h) ≤ ((z.e : ℝ) / 2^34)^2 := by
  let V' : Config := iso (orth h) ∘ U ∘ permE h
  have pt (i : Label) (k : Fin 3) :
      (2^34*((rc C - V') i k))^2 ≤ (z.err i k : ℝ)^2 := by
    have l := pow_le_pow_left₀ (abs_nonneg _) (component h enc i k) 2
    rw [sq_abs] at l
    change (2^34*(rc C i k - iso (orth h) (U (permE h i)) k))^2 ≤ _
    nlinarith only [l]
  have row (i : Label) : 2^68*‖(rc C - V') i‖^2 ≤ (dp (z.err i) (z.err i) : ℝ) := by
    rw [norm_xyz]; unfold dp; push_cast
    have p0 := pt i 0
    have p1 := pt i 1
    have p2 := pt i 2
    change (2^34*((rc C - V') i 0))^2 ≤ (z.err i 0 : ℝ)^2 at p0
    change (2^34*((rc C - V') i 1))^2 ≤ (z.err i 1 : ℝ)^2 at p1
    change (2^34*((rc C - V') i 2))^2 ≤ (z.err i 2 : ℝ)^2 at p2
    linarith only [p0,p1,p2]
  have bd : sm (fun i => dp (z.err i) (z.err i)) 25 ≤ z.e^2 :=
    of_decide_eq_true (bt (bt (bt (bt h).2).2).2).2
  rw [sm_eq, ← Fin.sum_univ_eq_sum_range] at bd
  have b : ∑ i : Label, (dp (z.err i) (z.err i) : ℝ) ≤ (z.e : ℝ)^2 := by exact_mod_cast bd
  have g := (sum_le_sum (s := (univ : Finset Label)) fun i _ => row i).trans b
  rw [← mul_sum] at g
  change (∑ i, ‖(rc C - V') i‖^2) ≤ _
  linarith

theorem rad_sound {r : Nat} (h : radiusK z q r = true) :
    0 ≤ (r:ℝ)/100000-z.e/2^34 ∧
    (q:ℝ)/2^40 ≤ ((r:ℝ)/100000-z.e/2^34)^2 := by
  have a : 100000*z.e ≤ r*2^34 := of_decide_eq_true (bt h).1
  have b : q*100000^2*2^28 ≤ (r*2^34-100000*z.e)^2 := of_decide_eq_true (bt h).2
  have ac := (Nat.cast_le (α := ℝ)).mpr a
  have bc := (Nat.cast_le (α := ℝ)).mpr b
  rw [Nat.cast_pow,Nat.cast_sub a] at bc
  push_cast at ac bc
  constructor <;> linarith

theorem physical (h : imageK z X C = true) (enc : Enc X U) {r : Nat}
    (hr : radiusK z q r = true) (hb : InB C q Y) : Phys U (((r:ℝ)/100000)^2) Y := by
  let π := permE h
  let O := iso (orth h)
  have a := rad_sound hr
  have small := mass_triangle a.1 (by positivity : 0 ≤ (z.e:ℝ)/2^34)
    ((inB_mass hb).trans a.2) (image_mass h enc)
  have add : (Y-rc C)+(rc C-O ∘ U ∘ π) = Y-O ∘ U ∘ π := by abel
  change mass ((Y-rc C)+(rc C-O ∘ U ∘ π)) ≤ _ at small
  rw [add, sub_add_cancel] at small
  refine ⟨π.symm, O.symm, le_trans (le_of_eq ?_) small⟩
  unfold mass
  rw [← π.symm.sum_comp (fun i => ‖(Y - O ∘ U ∘ π) i‖^2)]
  refine sum_congr rfl fun i _ => ?_
  change ‖O.symm (Y (π.symm i)) - U i‖^2 = ‖Y (π.symm i) - O (U (π (π.symm i)))‖^2
  rw [π.apply_symm_apply, ← O.norm_map (O.symm _ - _), map_sub, O.apply_symm_apply]

/-- The ball of a leaf lies in the ball of another table. -/
theorem target_any {D : Dat} (hu : ∀ i : Fin 25, unitOk D i = true) {r : Nat} (h : imageK z D.x C = true)
    (hr : radiusK z q r = true) (hb : InB C q Y) : Phys (tabC D) (((r:ℝ)/100000)^2) Y :=
  physical h (enc_of_close (D := D) (fun i => tab_close (hu i))) hr hb
end
end T25.Ref.Cell.Target
