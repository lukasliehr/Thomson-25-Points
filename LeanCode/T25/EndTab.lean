import T25.EndTabK
import T25.RefKind
import T25.TabClose
import T25.RefPairs
import T25.BallGlue

/-! # The end ball from a first comparison

The comparison of `T25/RefKind.lean` holds for every configuration of unit vectors that the integer table rounds (`TabOk.compare_close`), not only for the
normalized table. At the critical configuration the forces vanish. So a certificate without a soft penalty and with a positive gain shows: a minimizer
in the ball is the critical configuration (`end_table`). -/

namespace T25.Ref.Cert
open Finset CAP CAP.PSD CAP.Interval
open scoped RealInnerProductSpace

namespace TabOk
variable {D : Dat} {P : PSD.Params} {cols g n m : ℕ} {R2 : ℝ} {lo hi : ℕ → ℕ}

/-- **The comparison** of an aligned stationary configuration with a configuration that the table rounds. -/
theorem compare_close (K : TabOk D P cols g n m R2 lo hi) {X Y : Config} (hX : ∀ i, ‖X i‖ = 1) (hc : ∀ i : Fin 25, Close (xP D i) (X i))
    (hY : ∀ i, ‖Y i‖ = 1) (sy : stationary Y) (G : Gauge X (Y - X)) (hR : mass (Y - X) ≤ R2)
    (hw : ∀ i j : Fin 25, i < j → (lo (cls D i j) : ℝ) / 10000 ≤ chord Y i j ∧ chord Y i j ≤ (hi (cls D i j) : ℝ) / 10000) :
    lam D * mass (Y - X) ≤ (1 + 2 * (g / 100 : ℝ)) * (energy Y - energy X) + pen D * soft (softV D) (Y - X) -
      (1 + (g / 100 : ℝ)) * ∑ i, ⟪force X i, (Y - X) i⟫ := by
  have c := fun (i j : Fin 25) (h : i < j) => chord_close (hc i) (hc j) (hX i) (hX j) (K.cho i j h)
  refine table_compare hX hY sy G hR (wf D) (lo := fun i j => (lo (cls D i j) : ℝ) / 10000) (hi := fun i j => (hi (cls D i j) : ℝ) / 10000)
    (fun i j h => ⟨(hw i j h).1, (hw i j h).2, K.cl _ (K.lt i j h) _ (c i j h).1 (c i j h).2⟩) ?_
  exact pos_ok K.ok K.pn K.pw K.mix K.one K.psd hX hc
    (fun i j h => winOk_sound (K.win _ (K.lt i j h)) (c i j h).1) K.r2 K.R2
end TabOk

namespace EndT

/-! ### The table is the critical configuration -/

theorem near_sound {u : Ball} {x : ℝ} {n : ℕ} (hu : FEnc pr Ref.bi u x) (h : nearQ u n = true) :
    |2 ^ 34 * x - ((n : ℝ) - 2 ^ 36)| ≤ 1 := by
  rw [nearQ, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h3 : 1 ≤ n := Nat.le_of_ble_eq_true h3
  have hv : FEnc pr Ref.bi (ops.add u (ops.nat 4)) (x + (4 : ℕ)) := fadd_sound hu (fenc_nat 4)
  have a := gtQ_sound (by norm_num) h1 hv
  have b := ltQ_sound (by norm_num) h2 hv
  rw [div_lt_iff₀ (by norm_num)] at a
  rw [lt_div_iff₀ (by norm_num)] at b
  have e : ((Nat.sub n 1 : ℕ) : ℝ) = n - 1 := by rw [show Nat.sub n 1 = n - 1 from rfl, Nat.cast_sub h3]; simp
  rw [e] at a
  push_cast at a b
  rw [abs_le]
  constructor <;> linarith

theorem dec_slot (z k : ℕ) : ((dec 37 37 z k : ℤ) : ℝ) = (slot 37 z k : ℝ) - 2 ^ 36 := by
  have e : dec 37 37 z k = ((slot 37 z k : ℕ) : ℤ) - ((2 ^ 36 : ℕ) : ℤ) := by
    have : slot 37 z k &&& mask 37 = slot 37 z k := by
      rw [mask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (show slot 37 z k < 2 ^ 37 from slot_lt _ _ _)]
    change ((Nat.land (slot 37 z k) (mask 37) : ℕ) : ℤ) - _ = _
    rw [show Nat.land (slot 37 z k) (mask 37) = slot 37 z k from this]
    rfl
  rw [e]; push_cast; ring

theorem coor_one {D : Dat} {p : PN} (h : Critical p) (i : Fin 25) (m : Fin 3) (e : coorOk D i m = true) :
    |2 ^ 34 * conf p i m - ((slot 37 D.x (3 * i + m) : ℝ) - 2 ^ 36)| ≤ 1 := by
  unfold coorOk at e
  simp only [Cert.frcN_eq, frcB_eq] at e
  have he := near_env h
  have z : FEnc pr Ref.bi (bz ops envNear 0 0 i m).v (zR p i m) := (has_z (k := 0) (l := 0) he i m).v
  have r : FEnc pr Ref.bi (brad ops envNear 0 0 i).v (rR p i) := (has_rad (k := 0) (l := 0) he i).v
  rw [conf_val]
  exact near_sound (fmul_sound z r) e

theorem coor_all {D : Dat} (h : coorAll D = true) (i : Fin 25) : coorOk D i 0 = true ∧ coorOk D i 1 = true ∧ coorOk D i 2 = true := by
  have key : ∀ n, Nat.rec (motive := fun _ => Bool) true (fun i ih => and (and (coorOk D i 0) (and (coorOk D i 1) (coorOk D i 2))) ih) n = true →
      ∀ i < n, coorOk D i 0 = true ∧ coorOk D i 1 = true ∧ coorOk D i 2 = true := by
    intro n
    induction n with
    | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ n ih =>
      intro h i hi
      have h' := Bool.and_eq_true_iff.mp h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with q | rfl
      · exact ih h'.2 i q
      · have a := Bool.and_eq_true_iff.mp h'.1
        have b := Bool.and_eq_true_iff.mp a.2
        exact ⟨a.1, b.1, b.2⟩
  exact key 25 h i i.isLt

theorem close {D : Dat} (c : coorAll D = true) {p : PN} (h : Critical p) (i : Fin 25) : Close (xP D i) (conf p i) := by
  have e (k : ℕ) := dec_slot D.x k
  obtain ⟨c0, c1, c2⟩ := coor_all c i
  refine ⟨?_, ?_, ?_⟩
  · rw [show (xP D i).x = dec 37 37 D.x (3 * i) from rfl, e]; exact coor_one h i 0 c0
  · rw [show (xP D i).y = dec 37 37 D.x (3 * i + 1) from rfl, e]; exact coor_one h i 1 c1
  · rw [show (xP D i).z = dec 37 37 D.x (3 * i + 2) from rfl, e]; exact coor_one h i 2 c2

/-! ### The end ball -/
variable {D : Dat} {P : PSD.Params} {cols g n m : ℕ} {R2 : ℝ} {lo hi : ℕ → ℕ}

theorem win_sound {w k : ℕ} (h : winB D lo hi w k = true) {s t : ℝ} (hs1 : (sN D k : ℝ) < 2 ^ 20 * s) (hs2 : 2 ^ 20 * s < sN D k + 2)
    (ht : |t - s| ≤ w / 10000) (t2 : t ≤ 2) : (lo k : ℝ) / 10000 ≤ t ∧ t ≤ (hi k : ℝ) / 10000 := by
  unfold winB at h
  rw [Cert.frcN_eq] at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have h1 := Nat.le_of_ble_eq_true h1
  have h1 : (lo k + w) * 1048576 ≤ sN D k * 10000 := h1
  have h1 : ((lo k : ℝ) + w) * 1048576 ≤ sN D k * 10000 := by exact_mod_cast h1
  obtain ⟨t0, t1⟩ := abs_le.mp ht
  constructor
  · rw [div_le_iff₀ (by norm_num)]
    norm_num at hs1 hs2 ⊢; linarith
  · rw [le_div_iff₀ (by norm_num)]
    rcases Bool.or_eq_true_iff.mp h2 with h2 | h2
    · have : (20000 : ℝ) ≤ hi k := by exact_mod_cast Nat.le_of_ble_eq_true h2
      linarith
    · have h2 := Nat.le_of_ble_eq_true h2
      have h2 : (sN D k + 2) * 10000 + w * 1048576 ≤ hi k * 1048576 := h2
      have h2 : ((sN D k : ℝ) + 2) * 10000 + w * 1048576 ≤ hi k * 1048576 := by exact_mod_cast h2
      norm_num at hs1 hs2 ⊢; linarith

/-- **The end ball**: a minimizer in the ball of the certificate around the critical configuration is congruent to it. -/
theorem end_table (K : TabOk D P cols g n m R2 lo hi) (hk : D.W.kap = 0) (hl : 1100 < D.la) {w : ℕ} (wb : ∀ k < n, winB D lo hi w k = true)
    (hr : 2 * R2 ≤ ((w : ℝ) / 10000) ^ 2) (cc : coorAll D = true) {p : PN} (h : Critical p) {Y : Config} (hY : minimizes Y)
    (hd : mass (Y - conf p) ≤ R2) : Congruent Y (conf p) := by
  have hX := conf_unit p
  obtain ⟨Q, G, l⟩ := align_near hX hY.1.2
  set Z : Config := Q ∘ Y with hZ
  have uZ : ∀ i, ‖Z i‖ = 1 := fun i => by rw [hZ, Function.comp_apply, Q.norm_map, hY.1.2]
  have two : ∀ i j : Fin 25, i < j → |chord Z i j - chord (conf p) i j| ≤ w / 10000 := fun i j hij => by
    have a : |chord Z i j - chord (conf p) i j| ≤ ‖(Z - conf p) i - (Z - conf p) j‖ := by
      refine (abs_norm_sub_norm_le _ _).trans (le_of_eq (congrArg _ ?_))
      simp only [Pi.sub_apply]; abel
    have b : ‖(Z - conf p) i‖ ^ 2 + ‖(Z - conf p) j‖ ^ 2 ≤ mass (Z - conf p) := by
      rw [mass, ← sum_pair hij.ne (f := fun k => ‖(Z - conf p) k‖ ^ 2)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    have c := parallelogram_law_with_norm ℝ ((Z - conf p) i) ((Z - conf p) j)
    refine a.trans (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    nlinarith [mul_self_nonneg ‖(Z - conf p) i + (Z - conf p) j‖, l.trans hd]
  have hc := close cc h
  have cl := fun (i j : Fin 25) (q : i < j) => chord_close (hc i) (hc j) (hX i) (hX j) (K.cho i j q)
  have C := K.compare_close hX hc uZ (stationary_map (stationary_of_minimizes hY) Q) G (l.trans hd) fun i j q =>
    win_sound (wb _ (K.lt i j q)) (cl i j q).1 (cl i j q).2 (two i j q) ((norm_sub_le _ _).trans (by rw [uZ, uZ]; norm_num))
  have f : ∀ i, force (conf p) i = 0 := h.stationary
  have k0 : TabOk.pen D = 0 := by rw [TabOk.pen, hk]; simp
  rw [k0] at C
  simp only [f, inner_zero_left, sum_const_zero] at C
  rw [hZ, energy_map, ← hZ] at C
  have e0 : energy Y - energy (conf p) ≤ 0 := sub_nonpos.mpr (hY.2 _ h.admissible)
  have e1 : (1 + 2 * (g / 100 : ℝ)) * (energy Y - energy (conf p)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) e0
  have l0 : 0 < TabOk.lam D := by
    have : (1100 : ℝ) < D.la := by exact_mod_cast hl
    unfold TabOk.lam; apply div_pos <;> [linarith; positivity]
  have z : mass (Z - conf p) ≤ 0 := by
    by_contra q
    have := mul_pos l0 (not_le.mp q)
    linarith
  refine ⟨Q.symm, 1, fun i => ?_⟩
  have a : ‖(Z - conf p) i‖ ^ 2 ≤ 0 := (single_le_sum (f := fun k => ‖(Z - conf p) k‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans z
  have b : (Z - conf p) i = 0 := by
    rw [← norm_eq_zero]; exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm a (sq_nonneg _))
  have c : Q (Y i) = conf p i := sub_eq_zero.mp b
  rw [Equiv.Perm.one_apply, ← c, Q.symm_apply_apply]

/-- The integer table is close to the critical configuration as a whole. -/
theorem mass_tab (hu : ∀ i : Fin 25, unitOk D i = true) (cc : coorAll D = true) {p : PN} (h : Critical p) :
    mass (tabC D - conf p) ≤ 300 / 2 ^ 68 := by
  have hc := close cc h
  have one : ∀ i, ‖(tabC D - conf p) i‖ ^ 2 ≤ 12 / 2 ^ 68 := fun i => by
    obtain ⟨a0, a1, a2⟩ := hc i
    obtain ⟨b0, b1, b2⟩ := tab_close (hu i)
    have k : ∀ {x y u : ℝ}, |2 ^ 34 * x - u| ≤ 1 → |2 ^ 34 * y - u| ≤ 1 → (y - x) ^ 2 ≤ 4 / 2 ^ 68 := fun {x y u} hx hy => by
      have : |2 ^ 34 * (y - x)| ≤ 2 := by
        rw [show 2 ^ 34 * (y - x) = (2 ^ 34 * y - u) - (2 ^ 34 * x - u) by ring]; exact (abs_sub _ _).trans (by linarith)
      have := pow_le_pow_left₀ (abs_nonneg _) this 2
      rw [sq_abs, mul_pow] at this
      rw [le_div_iff₀ (by positivity)]; norm_num at this ⊢; linarith
    rw [Pi.sub_apply, norm_xyz]
    simp only [PiLp.sub_apply]
    have := k a0 b0; have := k a1 b1; have := k a2 b2
    linarith
  calc _ ≤ ∑ _i : Fin 25, (12 : ℝ) / 2 ^ 68 := sum_le_sum fun i _ => one i
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

/-- **The end ball**, measured from the integer table: the loss of the squared radius is below `2 ^ (-25)`. -/
theorem end_table' (K : TabOk D P cols g n m R2 lo hi) (hk : D.W.kap = 0) (hl : 1100 < D.la) {w : ℕ} (wb : ∀ k < n, winB D lo hi w k = true)
    (hr : 2 * R2 ≤ ((w : ℝ) / 10000) ^ 2) (cc : coorAll D = true) {p : PN} (h : Critical p) {Y : Config} (hY : minimizes Y)
    {r : ℝ} (r1 : r ≤ 1) (hr2 : r + 1 / 2 ^ 25 ≤ R2) (hd : mass (Y - tabC D) ≤ r) : Congruent Y (conf p) := by
  refine end_table K hk hl wb hr cc h hY (le_trans ?_ hr2)
  have t := mass_tab K.unit cc h
  have e : ∀ i, ‖(Y - conf p) i‖ ^ 2 ≤ (1 + 1 / 2 ^ 26) * ‖(Y - tabC D) i‖ ^ 2 + (1 + 2 ^ 26) * ‖(tabC D - conf p) i‖ ^ 2 := fun i => by
    have q : (Y - conf p) i = (Y - tabC D) i + (tabC D - conf p) i := by simp only [Pi.sub_apply]; abel
    rw [q]
    have n := norm_add_le ((Y - tabC D) i) ((tabC D - conf p) i)
    have n2 := pow_le_pow_left₀ (norm_nonneg _) n 2
    generalize ‖(Y - tabC D) i‖ = a at *
    generalize ‖(tabC D - conf p) i‖ = b at *
    refine n2.trans ?_
    have := sq_nonneg (a / 8192 - 8192 * b)
    norm_num at ⊢
    nlinarith
  have s := sum_le_sum fun i (_ : i ∈ univ) => e i
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at s
  change mass _ ≤ _ * mass _ + _ * mass _ at s
  have m0 : 0 ≤ mass (Y - tabC D) := sum_nonneg fun _ _ => sq_nonneg _
  norm_num at t s ⊢
  linarith
end EndT
end T25.Ref.Cert
