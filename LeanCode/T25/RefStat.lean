import T25.RefSym
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The critical configuration is stationary: the variation of the 24 parameters follows the force field up to a rotation about the
third axis (the point `2` is fixed in the family). The forces have no moment, so the rotation does not count. -/

namespace T25.Ref
open Finset Filter
open scoped RealInnerProductSpace Topology
noncomputable section

/-- The parameters on a line. -/
def lineP (p e : PN) (t : ℝ) : PN := fun k => p k + t * e k

theorem line_deriv (p e : PN) (k : Fin 24) : HasDerivAt (fun t => lineP p e t k) (e k) 0 :=
  (((hasDerivAt_id' (0:ℝ)).mul_const (e k)).const_add (p k)).congr_deriv (one_mul _)

theorem line_zero (p e : PN) : lineP p e 0 = p := by funext k; simp [lineP]

/-- The velocity of the coordinate with the code `c`. -/
def dval (e : PN) (c : ℕ) : ℝ := cond (Nat.beq (c % 2) 1) (-1) 1 * cond (Nat.ble 2 (c / 2)) (par e (c / 2 - 2)) 0

theorem val_deriv (p e : PN) (c : ℕ) : HasDerivAt (fun t => cval (lineP p e t) c) (dval e c) 0 := by
  unfold cval dval
  refine HasDerivAt.const_mul _ ?_
  cases Nat.ble 2 (c / 2)
  · exact hasDerivAt_const _ _
  · simp only [cond_true, par]
    split_ifs with h
    · exact line_deriv p e _
    · exact hasDerivAt_const _ _

theorem z_deriv (p e : PN) (i m : ℕ) : HasDerivAt (fun t => zR (lineP p e t) i m) (dval e (crd i m)) 0 := by
  simp only [zR_cval]; exact val_deriv p e _

theorem r_diff (p e : PN) (i : Fin 25) : DifferentiableAt ℝ (fun t => rR (lineP p e t) i) 0 := by
  simp only [rR_eq]
  have q := z_pos (lineP p e 0) i
  have d (m : ℕ) := (z_deriv p e i m).differentiableAt
  exact ((((d 0).pow 2).add ((d 1).pow 2)).add ((d 2).pow 2)).sqrt q.ne' |>.inv (Real.sqrt_pos.mpr q).ne'

/-- The coordinate of the point `i` that is `1` or `-1`. -/
def nn (i : Fin 25) : Fin 3 := cond (Nat.beq (crd i 0 / 2) 1) 0 (cond (Nat.beq (crd i 1 / 2) 1) 1 2)
/-- The point and the coordinate that show the parameter `k`. -/
def rp : Fin 24 → Fin 25 := ![0, 0, 1, 1, 3, 3, 4, 4, 5, 5, 6, 6, 8, 10, 10, 11, 11, 13, 14, 14, 15, 17, 17, 23]
def rm : Fin 24 → Fin 3 := ![0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 1]

theorem nn_unit : ∀ i : Fin 25, crd i (nn i) / 2 = 1 := by decide +kernel
theorem nn_perm : ∀ (k : Key) (i : Fin 25), nn (perm k i) = nn i := by decide +kernel
/-- Every coordinate is zero by a symmetry, or it is the unit, or it is the second coordinate of the point `2`, or it is the image of the stored coordinate of a parameter. -/
theorem kinds : ∀ (i : Fin 25) (m : Fin 3), (crd i m / 2 = 0 ∧ ∃ k, perm k i = i ∧ sgb k m = true) ∨ (crd i m / 2 = 1 ∧ m = nn i) ∨
    (crd i m / 2 = 0 ∧ i = 2 ∧ m = 1) ∨
    ∃ (q : Fin 24) (k : Key), rm q = m ∧ perm k (rp q) = i ∧ crd i m = 2 * (q.val + 2) + (sgb k m).toNat := by decide +kernel

theorem unit_sq (p : PN) (i : Fin 25) : zR p i (nn i) * zR p i (nn i) = 1 := by
  have h := nn_unit i
  rw [zR_cval, cval, h, show Nat.ble 2 1 = false from rfl]
  cases Nat.beq (crd i (nn i) % 2) 1 <;> norm_num

/-- The part of a field `A` at the point `i` that is orthogonal to the chart with the unit coordinate `nn i`. -/
def skew (p : PN) (A : Config) (i : Fin 25) (m : Fin 3) : ℝ := A i m - zR p i (nn i) * zR p i m * A i (nn i)

theorem skew_perm (p : PN) (A : Config) (equ : ∀ k i, symMap k (A i) = A (perm k i)) (k : Key) (i : Fin 25) (m : Fin 3) :
    skew p A (perm k i) m = sg (sgb k m) * skew p A i m := by
  have a (m : Fin 3) : A (perm k i) m = sg (sgb k m) * A i m := by rw [← equ, symMap_coord]
  rw [skew, skew, nn_perm, a, a, z_perm, z_perm]
  linear_combination (-(sg (sgb k m)) * zR p i (nn i) * zR p i m * A i (nn i)) * sg_sq (sgb k (nn i))

/-- The velocities of the parameters that move the points along the field `A`, up to radial parts. -/
def follow (p : PN) (A : Config) : PN := fun q => skew p A (rp q) (rm q) / rR p (rp q)

theorem follow_ok (p : PN) (A : Config) (equ : ∀ k i, symMap k (A i) = A (perm k i)) (h2 : A 2 1 = 0) (i : Fin 25) (m : Fin 3) :
    dval (follow p A) (crd i m) * rR p i = skew p A i m := by
  rcases kinds i m with ⟨h, k, hk, hs⟩ | ⟨h, rfl⟩ | ⟨h, rfl, rfl⟩ | ⟨q, k, rfl, rfl, hc⟩
  · have s := skew_perm p A equ k i m
    rw [hk, hs, sg, cond_true] at s
    rw [dval, h, show Nat.ble 2 0 = false from rfl, cond_false, mul_zero, zero_mul]
    linarith
  · rw [dval, h, show Nat.ble 2 1 = false from rfl, cond_false, mul_zero, zero_mul, skew, unit_sq]
    ring
  · have z : zR p (2 : Fin 25) (1 : Fin 3) = 0 := by
      rw [zR_cval]; exact (one_mul _).trans Nat.cast_zero
    rw [dval, h, show Nat.ble 2 0 = false from rfl, cond_false, mul_zero, zero_mul, skew, h2, z]
    ring
  · have r := (rR_pos p (rp q)).ne'
    have h2 : (2 * (q.val + 2) + (sgb k (rm q)).toNat) / 2 = q.val + 2 := by cases sgb k (rm q) <;> simp [Bool.toNat] <;> omega
    have h1 : cond (Nat.beq ((2 * (q.val + 2) + (sgb k (rm q)).toNat) % 2) 1) (-1 : ℝ) 1 = sg (sgb k (rm q)) := by
      cases sgb k (rm q)
      · rw [show (2 * (q.val + 2) + false.toNat) % 2 = 0 by simp [Bool.toNat]]; rfl
      · rw [show (2 * (q.val + 2) + true.toNat) % 2 = 1 by simp [Bool.toNat]]; rfl
    rw [skew_perm p A equ, r_perm, dval, hc, h1, h2, show Nat.ble 2 (q.val + 2) = true from Nat.ble_eq.mpr (by omega), cond_true,
      Nat.add_sub_cancel, par, dif_pos q.isLt, mul_assoc]
    congr 1
    exact div_mul_cancel₀ _ r

/-- The velocity of the rotation about the third axis. -/
def rotV (v : V) : V := WithLp.toLp 2 ![-(v 1), v 0, 0]
theorem rotV_skew (x y : V) : ⟪x, rotV y⟫ = -⟪y, rotV x⟫ := by
  rw [inner_xyz, inner_xyz]
  change x 0 * -(y 1) + x 1 * y 0 + x 2 * 0 = -(y 0 * -(x 1) + y 1 * x 0 + y 2 * 0)
  ring
theorem rotV_self (x : V) : ⟪x, rotV x⟫ = 0 := by have := rotV_skew x x; linarith
theorem rotV_sym (k : Key) (v : V) : symMap k (rotV v) = rotV (symMap k v) := by
  apply ext3
  · show sg (sgb k 0) * -(v 1) = -(sg (sgb k 1) * v 1)
    have a : sgb k 0 = false := by cases k <;> rfl
    have b : sgb k 1 = false := by cases k <;> rfl
    rw [a, b]; ring
  · show sg (sgb k 1) * v 0 = sg (sgb k 0) * v 0
    have a : sgb k 0 = false := by cases k <;> rfl
    have b : sgb k 1 = false := by cases k <;> rfl
    rw [a, b]
  · show sg (sgb k 2) * 0 = 0
    ring

/-- The forces of a configuration of unit vectors have no moment. -/
theorem moment (X : Config) : ∑ i, ⟪rowForce X i, rotV (X i)⟫ = 0 := by
  let f : Fin 25 → Fin 25 → ℝ := fun i j => (‖X i - X j‖⁻¹) ^ 3 * ⟪X j, rotV (X i)⟫
  have e : ∑ i, ⟪rowForce X i, rotV (X i)⟫ = ∑ i, ∑ j, f i j := by
    refine sum_congr rfl fun i _ => ?_
    rw [rowForce, sum_inner]
    refine sum_congr rfl fun j _ => ?_
    simp only [forceTerm, real_inner_smul_left, inner_sub_left, rotV_self, mul_zero, sub_zero, f]
  have s : ∑ i, ∑ j, f i j = -∑ i, ∑ j, f i j := by
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [f]
    rw [norm_sub_rev (X j) (X i), rotV_skew (X i) (X j)]
    ring
  rw [e]; linarith

set_option maxHeartbeats 2000000 in
theorem _root_.T25.Critical.stationary {p : PN} (hc : Critical p) : stationary (conf p) := by
  have had : admissible (conf p) := hc.admissible
  obtain ⟨hq, g0⟩ := critical_iff.mp hc
  let G := rowForce (conf p)
  let w : ℝ := -(G 2 1) / conf p 2 0
  let A : Config := fun i => G i + w • rotV (conf p i)
  have A2 : A 2 1 = 0 := by
    have h0 : conf p 2 0 ≠ 0 := by
      rw [conf_val, zR_cval]
      change cval p 2 * rR p (2 : Fin 25) ≠ 0
      rw [show cval p 2 = 1 from (one_mul _).trans Nat.cast_one, one_mul]
      exact (rR_pos p 2).ne'
    change G 2 1 + -(G 2 1) / conf p 2 0 * conf p 2 0 = 0
    rw [div_mul_cancel₀ _ h0]; ring
  have equ (k : Key) (i : Fin 25) : symMap k (A i) = A (perm k i) := by
    change symMap k (G i + w • rotV (conf p i)) = G (perm k i) + w • rotV (conf p (perm k i))
    rw [map_add, map_smul, rotV_sym, act, force_act]
  let e : PN := follow p A
  let Z : ℝ → Config := fun t => conf (lineP p e t)
  have zz : Z 0 = conf p := by simp only [Z, line_zero]
  let R : Fin 25 → ℝ := fun i => deriv (fun t => rR (lineP p e t) i) 0
  have hR (i : Fin 25) : HasDerivAt (fun t => rR (lineP p e t) i) (R i) 0 := (r_diff p e i).hasDerivAt
  let D : Config := fun i => WithLp.toLp 2 fun m : Fin 3 => dval e (crd i m) * rR p i + zR p i m * R i
  have hd (i : Fin 25) : HasDerivAt (fun t => Z t i) (D i) 0 := by
    have c : HasDerivAt (fun t => (fun m : Fin 3 => Z t i m)) (fun m : Fin 3 => D i m) 0 := by
      apply hasDerivAt_pi.mpr
      intro m
      have h := (z_deriv p e i m).fun_mul (hR i)
      rw [line_zero] at h
      simp only [Z, conf_val]
      exact h
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 c
  have ht (i : Fin 25) : ⟪Z 0 i, D i⟫ = 0 := by
    have eq1 : (fun t => ‖Z t i‖ ^ 2) = fun _ : ℝ => (1:ℝ) := by
      funext t; simp only [Z, conf_unit, one_pow]
    have h := (hd i).norm_sq
    rw [eq1] at h
    have := h.unique (hasDerivAt_const (0:ℝ) (1:ℝ))
    linarith
  have hDA : D = A := by
    funext i
    have wm (m : Fin 3) : D i m - A i m = (R i - zR p i (nn i) * A i (nn i)) * zR p i m := by
      change dval e (crd i m) * rR p i + zR p i m * R i - A i m = _
      rw [show dval e (crd i m) * rR p i = skew p A i m from follow_ok p A equ A2 i m, skew]
      ring
    have t : ⟪conf p i, D i - A i⟫ = 0 := by
      rw [inner_sub_right, show ⟪conf p i, A i⟫ = 0 by
        change ⟪conf p i, G i + w • rotV (conf p i)⟫ = 0
        rw [inner_add_right, real_inner_smul_right, rotV_self, mul_zero, add_zero]
        exact rowForce_tangent had i, sub_zero]; simpa only [zz] using ht i
    have t2 : (R i - zR p i (nn i) * A i (nn i)) * ((zR p i 0 ^ 2 + zR p i 1 ^ 2 + zR p i 2 ^ 2) * rR p i) = 0 := by
      rw [← t, inner_xyz]
      change _ = conf p i 0 * (D i 0 - A i 0) + conf p i 1 * (D i 1 - A i 1) + conf p i 2 * (D i 2 - A i 2)
      rw [wm, wm, wm, conf_val, conf_val, conf_val]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      ring
    have t3 := (mul_eq_zero.mp t2).resolve_right (mul_pos (z_pos p i) (rR_pos p i)).ne'
    ext m
    have := wm m
    rw [t3, zero_mul] at this
    exact sub_eq_zero.mp this
  have hE := hasDerivAt_energy (Z := Z) (s := 0) (D := D) (zz.symm ▸ had) hd ht
  have hF : HasDerivAt (fun t => energy (Z t)) 0 0 := by
    have w := (curve hq (lineP p e) e 0 (line_zero p e) (line_deriv p e)).1
    rw [slope_zero g0] at w
    have e' : (fun t => energy (Z t)) = fun t => (E (lineP p e t)).v := funext fun t => F_eqE _
    rw [e']; exact w
  have sum0 : ∑ i, ⟪G i, G i⟫ = 0 := by
    have e' := hE.unique hF
    rw [zz, hDA] at e'
    have m := moment (conf p)
    have s : ∑ i, ⟪rowForce (conf p) i, A i⟫ = ∑ i, ⟪G i, G i⟫ + w * ∑ i, ⟪rowForce (conf p) i, rotV (conf p i)⟫ := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      change ⟪G i, G i + w • rotV (conf p i)⟫ = _
      rw [inner_add_right, real_inner_smul_right]
    rw [s, m, mul_zero, add_zero] at e'
    exact e'
  intro i
  exact inner_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun i _ => real_inner_self_nonneg).mp sum0 i (mem_univ i))

end
end T25.Ref
