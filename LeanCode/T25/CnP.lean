import T25.CnK
import T25.RefCertP4

/-! Positivity of the sum of the pair polynomials with the additional term `(∑ᵢ lᵢ · dᵢ) |d|²`, from the kernel checks of `T25/CnK.lean`. -/

namespace T25.Ref
open Finset
open scoped RealInnerProductSpace

/-- The linear form of a displacement. -/
noncomputable def linN (l d : Config) : ℝ := ∑ i, ⟪l i, d i⟫

/-- The sum of the pair polynomials is at least `(lam - l(d)) |d|²` up to the penalty. -/
def PosN (X : Config) (S : Fin 3 → Config) (l : Config) (pen lam : ℝ) (w : Fin 25 → Fin 25 → Fin 11 → ℝ) (R2 : ℝ) (hi : Fin 25 → Fin 25 → ℝ) : Prop :=
  ∀ d : Config, (∀ i, ‖X i + d i‖ = 1) → Gauge X d → mass d ≤ R2 →
    (∀ i j, i < j → ‖X i - X j + (d i - d j)‖ ≤ hi i j) → lam * mass d ≤ polSum X w d + pen * soft S d + linN l d * mass d

namespace Cert
open MvPolynomial CAP.PSD
variable {D : Dat} {P : Params} {E : ℕ}
set_option maxRecDepth 100000

theorem map_liP {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (l : V3 ℤ) (u : V3 R) : f (liP (ringAr R) l u) = liP (ringAr S) l (u.map f) := by
  simp [liP, dot3, cst3]
theorem map_exP {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (l m : V3 ℤ) (u v : V3 R) :
    f (exP (ringAr R) l m u v) = exP (ringAr S) l m (u.map f) (v.map f) := by
  simp only [exP, ar_add, ar_mul, map_add, map_mul, map_liP, map_sq3]

theorem BV.liP {n : ℕ} {u : V3 (MvPolynomial (Fin n) ℤ)} (h : BV u) {l : V3 ℤ} (hl : BC l (2 ^ 36)) :
    B 1 1 (2 ^ 139 * (3 * (2 ^ 36 * 1))) (liP (ringAr _) l u) :=
  (B.int (n := n) (pw 139) (pw_abs 139).le).mul (hl.dot h)

theorem mixN_sound (hD : D.Ok) {i j : ℕ} (h : mixN D E i j = true) {u v : V3 ℝ} {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (hx : ∀ k, |six u v k| ≤ ρ) :
    |hP (ringAr ℝ) D.W (ptD D i) (ptD D j) (prD D i j) u v + exP (ringAr ℝ) (lP E i) (lP E j) u v| ≤ 1077 * 2 ^ 144 * ρ ^ 2 := by
  let U : V3 (MvPolynomial (Fin 6) ℤ) := ⟨X 0, X 1, X 2⟩
  let V : V3 (MvPolynomial (Fin 6) ℤ) := ⟨X 3, X 4, X 5⟩
  have hU : BV U := ⟨B.var _, B.var _, B.var _⟩
  have hV : BV V := ⟨B.var _, B.var _, B.var _⟩
  have b1 := hU.hP (hc := pr_c D i j) (W := D.W) (e := prD D i j) hD.a1 hD.a2 hD.k hV (bc_ptD D i) (bc_ptD D j)
  have b2 : B 2 4 (2 ^ 207) (exP (ringAr _) (lP E i) (lP E j) U V) :=
    (((hU.liP (bc37 E (3 * i))).mul hV.sq3).add ((hV.liP (bc37 E (3 * j))).mul hU.sq3)).mono (by decide) (by decide) (by norm_num)
  have b := (b1.add b2).mono (M' := 2 ^ 208) le_rfl le_rfl (by norm_num)
  have e : Int.add (hP intAr D.W (ptD D i) (ptD D j) (prD D i j) (at3 216 17 36 44) (at3 216 75 193 269))
      (exP intAr (lP E i) (lP E j) (at3 216 17 36 44) (at3 216 75 193 269))
      = eval (fun i => (2 : ℤ) ^ (216 * g6 i)) (hP (ringAr _) D.W (ptD D i) (ptD D j) (prD D i j) U V + exP (ringAr _) (lP E i) (lP E j) U V) := by
    rw [map_add, intAr_eq, map_hP, map_exP]
    change (_ + _ : ℤ) = _
    congr 1 <;> congr 1 <;> simp [V3.map, at3, U, V, g6, pw_cast]
  have r : hP (ringAr ℝ) D.W (ptD D i) (ptD D j) (prD D i j) u v + exP (ringAr ℝ) (lP E i) (lP E j) u v
      = aeval (six u v) (hP (ringAr _) D.W (ptD D i) (ptD D j) (prD D i j) U V + exP (ringAr _) (lP E i) (lP E j) U V) := by
    have a1 := map_hP (aeval (six u v) : MvPolynomial (Fin 6) ℤ →ₐ[ℤ] ℝ).toRingHom D.W (ptD D i) (ptD D j) (prD D i j) U V
    have a2 := map_exP (aeval (six u v) : MvPolynomial (Fin 6) ℤ →ₐ[ℤ] ℝ).toRingHom (lP E i) (lP E j) U V
    rw [map_add]
    refine Eq.trans ?_ (congrArg₂ (· + ·) a1 a2).symm
    congr 1 <;> congr 1 <;> simp [V3.map, U, V, six]
  rw [r]
  have hk : small 216 145 1077 _ = true := h
  rw [e] at hk
  have := aeval_small (t := 145) (w := 216) good6 (M := 2 ^ 208) (by exact_mod_cast b) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hk h0 h1 hx
  simpa using this

theorem oneN_sound (hD : D.Ok) {i : ℕ} (h : oneN D E i = true) {u : V3 ℝ} {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (hx : ∀ k, |three u k| ≤ ρ) :
    |onP (ringAr ℝ) D.W D.R2 D.la (ptD D) (prD D) (diD D) i u + liP (ringAr ℝ) (lP E i) u * sq3 (ringAr ℝ) u| ≤ 101 * 2 ^ 144 * ρ ^ 2 := by
  let U : V3 (MvPolynomial (Fin 3) ℤ) := ⟨X 0, X 1, X 2⟩
  have hU : BV U := ⟨B.var _, B.var _, B.var _⟩
  have b1 := hU.onP (W := D.W) hD.a1 hD.a2 hD.k (bc_ptD D) (R2 := D.R2) (la := D.la) hD.r hD.l (E := prD D) (pr_c D) (diD D) i
  have b2 : B 2 4 (2 ^ 210) (liP (ringAr _) (lP E i) U * sq3 (ringAr _) U) :=
    ((hU.liP (bc37 E (3 * i))).mul hU.sq3).mono (by decide) (by decide) (by norm_num)
  have b := (b1.add b2).mono (M' := 2 ^ 211) le_rfl le_rfl (by norm_num)
  have e : Int.add (onP intAr D.W D.R2 D.la (ptD D) (prD D) (diD D) i (at3 216 1 5 25)) (Int.mul (liP intAr (lP E i) (at3 216 1 5 25)) (sq3 intAr (at3 216 1 5 25)))
      = eval (fun i => (2 : ℤ) ^ (216 * g3 i)) (onP (ringAr _) D.W D.R2 D.la (ptD D) (prD D) (diD D) i U + liP (ringAr _) (lP E i) U * sq3 (ringAr _) U) := by
    rw [map_add, map_mul, intAr_eq, map_onP, map_liP, map_sq3]
    change (_ + _ * _ : ℤ) = _
    congr 1
    · congr 1; simp [V3.map, at3, U, g3, pw_cast]
    · congr 1 <;> congr 1 <;> simp [V3.map, at3, U, g3, pw_cast]
  have r : onP (ringAr ℝ) D.W D.R2 D.la (ptD D) (prD D) (diD D) i u + liP (ringAr ℝ) (lP E i) u * sq3 (ringAr ℝ) u
      = aeval (three u) (onP (ringAr _) D.W D.R2 D.la (ptD D) (prD D) (diD D) i U + liP (ringAr _) (lP E i) U * sq3 (ringAr _) U) := by
    have a1 := map_onP (aeval (three u) : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] ℝ).toRingHom D.W D.R2 D.la (ptD D) (prD D) (diD D) i U
    have a2 := map_liP (aeval (three u) : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] ℝ).toRingHom (lP E i) U
    have a3 := map_sq3 (aeval (three u) : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] ℝ).toRingHom U
    rw [map_add, map_mul]
    refine Eq.trans ?_ (congrArg₂ (· + ·) a1 (congrArg₂ (· * ·) a2 a3)).symm
    congr 1
    · congr 1; simp [V3.map, U, three]
    · congr 1 <;> congr 1 <;> simp [V3.map, U, three]
  rw [r]
  have hk : small 216 145 101 _ = true := h
  rw [e] at hk
  have := aeval_small (t := 145) (w := 216) good3 (M := 2 ^ 211) (by exact_mod_cast b) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hk h0 h1 hx
  simpa using this

theorem mixN_le (hD : D.Ok) {i j : ℕ} (h : mixN D E i j = true) {u v : V3 ℝ} (h1 : nn u + nn v ≤ 1) :
    |hP (ringAr ℝ) D.W (ptD D i) (ptD D j) (prD D i j) u v + exP (ringAr ℝ) (lP E i) (lP E j) u v| ≤ 1077 * 2 ^ 144 * (nn u + nn v) := by
  have n0 := add_nonneg (nn_nonneg u) (nn_nonneg v)
  have := mixN_sound hD h (u := u) (v := v) (ρ := √(nn u + nn v)) (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr h1) (fun k => by
    refine Real.abs_le_sqrt ?_
    have := sq_nonneg u.x; have := sq_nonneg u.y; have := sq_nonneg u.z
    have := sq_nonneg v.x; have := sq_nonneg v.y; have := sq_nonneg v.z
    fin_cases k <;> simp [six, nn] <;> linarith)
  rwa [Real.sq_sqrt n0] at this

theorem oneN_le (hD : D.Ok) {i : ℕ} (h : oneN D E i = true) {u : V3 ℝ} (h1 : nn u ≤ 1) :
    |onP (ringAr ℝ) D.W D.R2 D.la (ptD D) (prD D) (diD D) i u + liP (ringAr ℝ) (lP E i) u * sq3 (ringAr ℝ) u| ≤ 101 * 2 ^ 144 * nn u := by
  have := oneN_sound hD h (u := u) (ρ := √(nn u)) (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr h1) (fun k => by
    refine Real.abs_le_sqrt ?_
    have := sq_nonneg u.x; have := sq_nonneg u.y; have := sq_nonneg u.z
    fin_cases k <;> simp [three, nn] <;> linarith)
  rwa [Real.sq_sqrt (nn_nonneg u)] at this

/-- The linear form of the numbers `E`. -/
noncomputable def linV (E : ℕ) (i : Fin 25) : V := !₂[((lP E i).x : ℝ) / 2 ^ 32, ((lP E i).y : ℝ) / 2 ^ 32, ((lP E i).z : ℝ) / 2 ^ 32]

theorem liP_v3 (i : Fin 25) (z : V) : liP (ringAr ℝ) (lP E i) (v3 z) = 2 ^ 171 * ⟪linV E i, z⟫ := by
  rw [inner_xyz]
  simp only [liP, linV, dot3, cst3, v3, ar_add, ar_mul, ar_int, pw_cast, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  ring

/-- The sum of the additional terms. -/
theorem extra_sum (d : Config) : pairSum (fun i j => exP (ringAr ℝ) (lP E i) (lP E j) (v3 (d i)) (v3 (d j))) +
    ∑ i : Fin 25, liP (ringAr ℝ) (lP E i) (v3 (d i)) * sq3 (ringAr ℝ) (v3 (d i)) = 2 ^ 171 * (linN (linV E) d * mass d) := by
  have a := pairSum_prod (fun i => liP (ringAr ℝ) (lP E i) (v3 (d i))) fun i => nn (v3 (d i))
  have e : pairSum (fun i j => exP (ringAr ℝ) (lP E i) (lP E j) (v3 (d i)) (v3 (d j))) =
      pairSum (fun i j => liP (ringAr ℝ) (lP E i) (v3 (d i)) * nn (v3 (d j)) + liP (ringAr ℝ) (lP E j) (v3 (d j)) * nn (v3 (d i))) :=
    pairSum_congr fun i j _ => by simp only [exP, ar_add, ar_mul, sq3_nn]
  have wm : ∑ i, nn (v3 (d i)) = mass d := sum_congr rfl fun i _ => nn_v3 _
  have l : ∑ i : Fin 25, liP (ringAr ℝ) (lP E i) (v3 (d i)) = 2 ^ 171 * linN (linV E) d := by
    rw [linN, mul_sum]; exact sum_congr rfl fun i _ => liP_v3 i _
  simp only [sq3_nn]
  rw [e, a, wm, l]
  ring

/-- **Positivity** from the kernel checks. -/
theorem posN_ok {cols : ℕ} (hD : D.Ok) (hn : P.n = 225) (hw : D.W.w = P.w ∧ D.W.a = P.a) (hm : ∀ i j : Fin 25, i < j → mixN D E i j = true) (ho : ∀ i : Fin 25, oneN D E i = true) (hp : check P D.rows cols = true)
    {X : Config} (hX : ∀ i, ‖X i‖ = 1) (hc : ∀ i : Fin 25, Close (xP D i) (X i)) {R2 : ℝ} {hi : Fin 25 → Fin 25 → ℝ}
    (wi : ∀ i j : Fin 25, i < j → WinC (prD D i j).c (hi i j) ‖X i - X j‖) (h2 : R2 ≤ 1 / 2) (hR : R2 * 2 ^ 16 ≤ D.R2) :
    PosN X (softV D) (linV E) (D.W.kap / 2 ^ 20) ((D.la - 1100) / 2 ^ 20) (wf D) R2 hi := by
  intro d hd hg mR hw9
  have m0 : 0 ≤ mass d := sum_nonneg fun _ _ => sq_nonneg _
  have id := identity D fun i => v3 (d i)
  have wm : ∑ i, nn (v3 (d i)) = mass d := sum_congr rfl fun i _ => nn_v3 _
  have w1 : ∀ i, ‖d i‖ ^ 2 ≤ mass d := fun i => single_le_sum (f := fun i => ‖d i‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have w2 : ∀ i j, i < j → ‖d i‖ ^ 2 + ‖d j‖ ^ 2 ≤ 1 / 2 := fun i j hij => by
    refine le_trans ?_ (mR.trans h2)
    rw [mass, ← sum_pair hij.ne (f := fun k => ‖d k‖ ^ 2)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have w3 : ∀ i, 2 * nn (v3 (d i)) ≤ 1 := fun i => by rw [nn_v3]; linarith [w1 i]
  have rl : ∀ i : Fin 25, |relP (ringAr ℝ) (ptD D i).x (v3 (d i))| ≤ 2 * l1 (v3 (d i)) := fun i => rel_le (hc i) (hX i) (hd i)
  have gs := gauge_small (x := fun i => (ptD D i).x) hc hg
  have mn := matrix_nonneg hn hw hp fun i => v3 (d i)
  have b1 := pairSum_le (f := fun i j => -(1077 * 2 ^ 144 * (nn (v3 (d i)) + nn (v3 (d j)))))
    (g := fun i j => hP (ringAr ℝ) D.W (ptD D i) (ptD D j) (prD D i j) (v3 (d i)) (v3 (d j)) + exP (ringAr ℝ) (lP E i) (lP E j) (v3 (d i)) (v3 (d j))) fun i j hij =>
      (abs_le.mp (mixN_le hD (hm i j hij) (by linarith [w3 i, w3 j]))).1
  have b2 := sum_le_sum (s := univ) (f := fun i : Fin 25 => -(101 * 2 ^ 144 * nn (v3 (d i))))
    (g := fun i : Fin 25 => onP (ringAr ℝ) D.W D.R2 D.la (ptD D) (prD D) (diD D) i (v3 (d i)) + liP (ringAr ℝ) (lP E i) (v3 (d i)) * sq3 (ringAr ℝ) (v3 (d i))) fun i _ =>
      (abs_le.mp (oneN_le hD (ho i) (by linarith [w3 i, nn_nonneg (v3 (d i))]))).1
  have b3 := pairSum_nonneg fun i j => sqs_nonneg 44 (prD D i j).y 27 9 (m9 (v3 (d i)) ++ (m9 (v3 (d j)) ++ p9 (v3 (d i)) (v3 (d j))))
  have b4 := pairSum_le (f := fun i j => -(12 * 2 ^ 43 * (nn (v3 (d i)) + nn (v3 (d j)))))
    (g := fun i j => relP (ringAr ℝ) (ptD D i).x (v3 (d i)) * dots (ringAr ℝ) 44 44 (prD D i j).y (p9 (v3 (d i)) (v3 (d j))) 243
            + relP (ringAr ℝ) (ptD D j).x (v3 (d j)) * dots (ringAr ℝ) 44 44 (prD D i j).y (p9 (v3 (d i)) (v3 (d j))) 252) fun i j _ => by
      have li := l1_le_two (w3 i)
      have lj := l1_le_two (w3 j)
      have zi := l1_nonneg (v3 (d i))
      have zj := l1_nonneg (v3 (d j))
      have si := l1_sq (v3 (d i))
      have sj := l1_sq (v3 (d j))
      have c1 := mul_le_mul (rl i) (dots_p9 (prD D i j).y 243 (v3 (d i)) (v3 (d j))) (abs_nonneg _) (by positivity)
      have c2 := mul_le_mul (rl j) (dots_p9 (prD D i j).y 252 (v3 (d i)) (v3 (d j))) (abs_nonneg _) (by positivity)
      rw [← abs_mul] at c1 c2
      have c1 := (abs_le.mp c1).1
      have c2 := (abs_le.mp c2).1
      have e1 : 2 * l1 (v3 (d i)) * (2 ^ 43 * (l1 (v3 (d i)) * l1 (v3 (d j)))) ≤ 12 * 2 ^ 43 * nn (v3 (d i)) := by
        have : l1 (v3 (d i)) ^ 2 * l1 (v3 (d j)) ≤ l1 (v3 (d i)) ^ 2 * 2 := mul_le_mul_of_nonneg_left lj (sq_nonneg _)
        linarith
      have e2 : 2 * l1 (v3 (d j)) * (2 ^ 43 * (l1 (v3 (d i)) * l1 (v3 (d j)))) ≤ 12 * 2 ^ 43 * nn (v3 (d j)) := by
        have : l1 (v3 (d j)) ^ 2 * l1 (v3 (d i)) ≤ l1 (v3 (d j)) ^ 2 * 2 := mul_le_mul_of_nonneg_left li (sq_nonneg _)
        linarith
      linarith
  have b9 : 0 ≤ pairSum fun i j => winP (ringAr ℝ) (prD D i j).c (ptD D i).x (ptD D j).x (v3 (d i)) (v3 (d j)) *
      sigP (ringAr ℝ) (prD D i j).y (v3 (d i)) (v3 (d j)) := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    split
    · rename_i hij
      have par := parallelogram_law_with_norm ℝ (d i) (d j)
      have hs : ‖d i - d j‖ ≤ 1 := by nlinarith [sq_nonneg ‖d i + d j‖, w2 i j hij, norm_nonneg (d i - d j)]
      exact mul_nonneg (win_nonneg (hc i) (hc j) hs (wi i j hij) (hw9 i j hij)) (sigP_nonneg ..)
    · exact le_rfl
  have b5 : ∑ i : Fin 25, relP (ringAr ℝ) (ptD D i).x (v3 (d i)) ^ 2 ≤ 12 * mass d := by
    rw [← wm, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← sq_abs]
    have := pow_le_pow_left₀ (abs_nonneg _) (rl i) 2
    linarith [l1_sq (v3 (d i))]
  have n0 : 0 ≤ ∑ i : Fin 25, nuP (ringAr ℝ) (ptD D i).u (v3 (d i)) := sum_nonneg fun i _ => sqs_nonneg ..
  have b6 : 0 ≤ (∑ i : Fin 25, nuP (ringAr ℝ) (ptD D i).u (v3 (d i))) * (D.R2 - 2 ^ 16 * mass d) := mul_nonneg n0 (by linarith)
  have b7 := pairSum_le (f := fun i j => polP (ringAr ℝ) (prD D i j).b (ptD D i).x (ptD D j).x (v3 (d i)) (v3 (d j)) + (-2 ^ 156) * (nn (v3 (d i)) + nn (v3 (d j))))
    (g := fun i j => 2 ^ 171 * pol (wf D i j) ⟪X i - X j, d i - d j⟫ (‖d i - d j‖ ^ 2) (‖d i‖ ^ 2 + ‖d j‖ ^ 2 - ‖d i - d j‖ ^ 2 / 2)) fun i j hij => by
      have := pair_le (D := D) (d := d) (hc i) (hc j) (hX i) (hX j) (w2 i j hij)
      rw [nn_v3, nn_v3]
      linarith
  have ones := pairSum_one fun i => nn (v3 (d i))
  rw [wm] at ones
  rw [pairSum_add, pairSum_mul, pairSum_mul, ones] at b7
  rw [show (fun i j : Fin 25 => -(1077 * 2 ^ 144 * (nn (v3 (d i)) + nn (v3 (d j))))) = fun i j => (-(1077 * 2 ^ 144)) * (nn (v3 (d i)) + nn (v3 (d j))) from
    by funext i j; ring, pairSum_mul, ones] at b1
  rw [show (fun i j : Fin 25 => -(12 * 2 ^ 43 * (nn (v3 (d i)) + nn (v3 (d j))))) = fun i j => (-(12 * 2 ^ 43)) * (nn (v3 (d i)) + nn (v3 (d j))) from
    by funext i j; ring, pairSum_mul, ones] at b4
  rw [show (fun i : Fin 25 => -(101 * 2 ^ 144 * nn (v3 (d i)))) = fun i => (-(101 * 2 ^ 144)) * nn (v3 (d i)) from by funext i; ring, ← mul_sum, wm] at b2
  rw [pairSum_add] at b1
  rw [sum_add_distrib (s := univ)] at b2
  have ex := extra_sum (E := E) d
  simp only at id gs
  rw [wm, soft_eq] at id
  rw [id] at b7
  change _ ≤ 2 ^ 171 * polSum X (wf D) d at b7
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ 171)
  rw [mul_add, mul_add, show 2 ^ 171 * ((D.la - 1100) / 2 ^ 20 * mass d) = 2 ^ 151 * (D.la * mass d) - 2 ^ 151 * 1100 * mass d by ring,
    show 2 ^ 171 * (D.W.kap / 2 ^ 20 * soft (softV D) d) = 2 ^ 151 * (D.W.kap * soft (softV D) d) by ring]
  linarith

end Cert
end T25.Ref
