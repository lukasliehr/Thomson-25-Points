import T25.BallGen
import T25.BallNearK

/-! # The nearest table

Let the tables `X t` with the radii `√(R t)` cover the domain. A minimizer is relabelled and rotated such that its power `|Q ∘ Y ∘ σ - X t|² - R t` is the least
over all tables, relabellings and isometries (`exists_near`). It lies in the ball `t`, and every copy of a table gives a linear inequality (`Near`). No order of
the tables is needed: every ball only has to show that such a minimizer is a copy of the critical configuration (`StepN`, `endsN`). -/

namespace T25.Glue
open Finset T25.Ref
open scoped RealInnerProductSpace

/-- The power of `Y` for the table `t` is the least. -/
def Near {n : ℕ} (X : Fin n → Config) (R : Fin n → ℝ) (t : Fin n) (Y : Config) : Prop :=
  ∀ (s : Fin n) (σ : Equiv.Perm Label) (Q : V ≃ₗᵢ[ℝ] V), mass (Y - X t) - R t ≤ mass (Q ∘ Y ∘ σ - X s) - R s

/-- What the ball `t` shows. -/
def StepN {n : ℕ} (X : Fin n → Config) (R : Fin n → ℝ) (t : Fin n) : Prop :=
  ∀ p, Critical p → ∀ Y, minimizes Y → mass (Y - X t) ≤ R t → Near X R t Y → Congruent Y (conf p)

/-- The matrix of an isometry. -/
theorem mat_iso (Q : V ≃ₗᵢ[ℝ] V) : ∃ U ∈ Matrix.orthogonalGroup (Fin 3) ℝ, ∀ (v : V) (k : Fin 3), Q v k = U.mulVec v.ofLp k := by
  let e : Fin 3 → V := fun l => EuclideanSpace.single l 1
  let U : Matrix (Fin 3) (Fin 3) ℝ := fun k l => Q (e l) k
  have ex : ∀ v : V, v = ∑ l, v l • e l := fun v => by
    ext k; fin_cases k <;> simp [e, Fin.sum_univ_three]
  refine ⟨U, ?_, fun v k => ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff']
    ext k l
    have a : ⟪Q (e k), Q (e l)⟫ = ⟪e k, e l⟫ := Q.inner_map_map _ _
    rw [PiLp.inner_apply] at a
    change ∑ i, Q (e k) i * Q (e l) i = _
    refine (sum_congr rfl fun i _ => ?_).trans (a.trans ?_)
    · simp [mul_comm]
    · by_cases h : k = l
      · subst h; simp [e]
      · simp [e, Matrix.one_apply, h, EuclideanSpace.inner_single_left]
  · conv_lhs => rw [ex v]
    rw [map_sum]
    simp only [map_smul, Matrix.mulVec, dotProduct, U, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun i _ => mul_comm _ _

/-- The best isometry for a table. -/
theorem align_min {X Y : Config} (hy : ∀ i, ‖Y i‖ = 1) : ∃ Q : V ≃ₗᵢ[ℝ] V, ∀ Q' : V ≃ₗᵢ[ℝ] V, mass (Q ∘ Y - X) ≤ mass (Q' ∘ Y - X) := by
  let F := Align.alignF (fun i => (Y i).ofLp) (fun i => (X i).ofLp)
  have hcont : ContinuousOn F {U : Matrix (Fin 3) (Fin 3) ℝ | U ∈ Matrix.orthogonalGroup (Fin 3) ℝ} := by
    refine Continuous.continuousOn ?_
    unfold F Align.alignF
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun k _ => continuous_const.mul ?_
    exact (continuous_apply k).comp (continuous_id.matrix_mulVec continuous_const)
  obtain ⟨U, hU, hmax⟩ := Align.isCompact_orth.exists_isMaxOn ⟨1, Submonoid.one_mem (Matrix.orthogonalGroup (Fin 3) ℝ)⟩ hcont
  have hmax := isMaxOn_iff.mp hmax
  have key : ∀ (Q : V ≃ₗᵢ[ℝ] V) (T : Matrix (Fin 3) (Fin 3) ℝ), (∀ (v : V) (k : Fin 3), Q v k = T.mulVec v.ofLp k) →
      mass (Q ∘ Y - X) = ∑ i, (1 + ‖X i‖ ^ 2) - 2 * F T := fun Q T hT => by
    rw [mass, show F T = ∑ i, ⟪X i, Q (Y i)⟫ from sum_congr rfl fun i _ => by
      rw [PiLp.inner_apply]; exact sum_congr rfl fun k _ => by rw [← hT]; simp [mul_comm], mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [Pi.sub_apply, Function.comp_apply, norm_sub_sq_real, Q.norm_map, hy, real_inner_comm]; ring
  refine ⟨Cell.Target.iso hU, fun Q' => ?_⟩
  obtain ⟨T, hT, eT⟩ := mat_iso Q'
  rw [key _ U fun v k => rfl, key Q' T eT]
  linarith [hmax T hT]

/-- **The nearest table.** -/
theorem exists_near {n : ℕ} {X : Fin n → Config} {R : Fin n → ℝ} {Y : Config} (hy : ∀ i, ‖Y i‖ = 1) (h : Balls X R Y) :
    ∃ (t : Fin n) (σ : Equiv.Perm Label) (Q : V ≃ₗᵢ[ℝ] V), mass (Q ∘ Y ∘ σ - X t) ≤ R t ∧ Near X R t (Q ∘ Y ∘ σ) := by
  choose q hq using fun a : Fin n × Equiv.Perm Label => align_min (X := X a.1) (Y := Y ∘ a.2) fun i => hy (a.2 i)
  obtain ⟨t0, σ0, Q0, m0⟩ := h
  haveI : Nonempty (Fin n × Equiv.Perm Label) := ⟨(t0, σ0)⟩
  obtain ⟨⟨t, σ⟩, ht⟩ := Finite.exists_min fun a : Fin n × Equiv.Perm Label => mass (q a ∘ Y ∘ a.2 - X a.1) - R a.1
  refine ⟨t, σ, q (t, σ), ?_, fun s τ Q => ?_⟩
  · have a := ht (t0, σ0)
    have b := hq (t0, σ0) Q0
    dsimp only at a b
    linarith
  · have a := ht (s, τ.trans σ)
    have b := hq (s, τ.trans σ) ((q (t, σ)).trans Q)
    dsimp only at a b
    exact a.trans (sub_le_sub_right b _)

/-- **The balls lead to the reference.** -/
theorem endsN {n : ℕ} {X : Fin n → Config} {R : Fin n → ℝ} (ball : ∀ t, StepN X R t) : SEnd (Balls X R) := by
  intro p cr Y hY h
  obtain ⟨t, σ, Q, m, nr⟩ := exists_near hY.1.2 h
  exact congruent_perm σ (congruent_iso Q (ball t p cr _ (minimizes_iso (minimizes_perm hY σ) Q) m nr))

/-- A ball that is finished without other tables. -/
theorem stepN_of {n : ℕ} {X : Fin n → Config} {R : Fin n → ℝ} {t : Fin n} (h : Step (n := 1) (fun _ => X t) (fun _ => R t) 0) : StepN X R t :=
  fun p cr Y hY hm _ => (h p cr Y hY hm).elim id fun ⟨s, hs, _⟩ => absurd hs (by omega)
end T25.Glue

namespace T25.Ref.Cell
open Finset CAP T25.Pd

/-! ### The inequality of a copy in a leaf -/

/-- The power for the ball `(C, q')` is at least that for the ball `(c, q)`. -/
def Pwr (c q C q' : ℕ) (Y : Config) : Prop :=
  (∑ r ∈ range 75, (yc Y r - kz c r / 2 ^ 20) ^ 2) - (q : ℝ) / 2 ^ 40 ≤ (∑ r ∈ range 75, (yc Y r - kz C r / 2 ^ 20) ^ 2) - (q' : ℝ) / 2 ^ 40

theorem pow_fac {c q C q' : ℕ} {Y : Config} (h : Pwr c q C q' Y) {W : ℕ} (eW : (W : ℤ) = ∑ r ∈ range 75, (kz c r - kz C r) ^ 2) :
    Fac (vv c Y) (67108864 * gN + (colN C * (8192 * pB 75) + q' * pB 5775)) (q * pB 5775 + (67108864 * gN + (colN c * (8192 * pB 75) + W * pB 5775)))
      (67108864 + q + (68719476736 + (W + q'))) := by
  obtain ⟨M, a, b, d⟩ := ball_mat c C q' Y eW
  refine ⟨fun r s => (dgm 67108864 r s + cor (-(q : ℤ)) r s) + (-1 : ℤ) * M r s, ?_, fun r _ s _ => ?_, ?_⟩
  · rw [ev_add, ev_smul, a, ev_add, ev_dgm, ev_cor', ← gN_z]; push_cast; ring
  · have a := cor_abs (-(q : ℤ)) r s
    rw [abs_neg, Nat.abs_cast] at a
    have := dgm_le 67108864 r s
    have b := b r s
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, abs_one, one_mul]
    push_cast
    exact add_le_add ((abs_add_le _ _).trans (by norm_num at this ⊢; linarith)) b
  · rw [U_add, U_smul, d, U_add, U_dgm, U_cor2, vv63, sum_vv fun _ x => x ^ 2]
    unfold Pwr at h
    push_cast
    have h := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 67108864)
    norm_num at h ⊢; linarith

/-- **The end of the first step with a nearer table**: a contradiction. -/
theorem finV_sound {l : List ℕ} {c q : ℕ} {s : Stp} {P N B : ℕ} {Y : Config} (hB : InB c q Y) (hp : Pwr c q s.c s.q Y) (h1 : 1 ≤ s.l) (hl : s.l ≤ s.t0)
    (h : fin (envOf l) c q s P N B = true) (f : Fac (vv c Y) P N B) : False := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hl
  unfold fin at h
  have z : Nat.beq s.l 0 = false := by
    rcases h : Nat.beq s.l 0 with _ | _
    · rfl
    · have := Nat.eq_of_beq_eq_true h; omega
  simp only [frcN_eq, na, nm, ns, sl, lane_L, z, cond_false, e5935] at h
  have f1 := (f.add ((ball_fac hB).smul k)).add ((pow_fac hp (W_eq c s.c)).smul s.l)
  refine lst1_sound h (c := c) (Y := Y) ?_
  have e : (envOf l).g = gN := rfl
  rw [e, hk]
  convert f1 using 1 <;> ring

theorem fstV_sound {l : List ℕ} {T : Tbl} {lo hi : ℕ} {s : Stp} {Y : Config} (hT : TabIn T l Y) (hB : InB T.c T.q Y) (hp : Pwr T.c T.q s.c s.q Y) (h1 : 1 ≤ s.l)
    (hl : s.l ≤ s.t0) (H : ∀ k s, l[k]? = some s → InS s (slot 48 lo k) (slot 48 hi k) Y) (h : fst (envOf l) T lo hi s = true) : False := by
  unfold fst at h
  have h1' := bt h
  have h2 := bt h1'.1
  have h3 := bt h2.2
  have h5 := bt h3.2
  have f := (tab_fac hT (nb h2.1) (nb h3.1) (nb h5.1) (nb h5.2)).smul s.ta
  have h4 := h1'.2
  simp only [frcN_eq, na, nm, sl, e384964, e5968] at h4
  obtain ⟨P, N, B, g1, g2⟩ := slb_sound l 0 _ _ _ (by simpa using H) h4 f
  exact finV_sound hB hp h1 hl g1 g2

/-! ### The inequality of a copy after region steps -/

theorem pow_fac2 {c c0 q C q' : ℕ} {Y : Config} (h : Pwr c0 q C q' Y) {W0 W : ℕ} (e0 : (W0 : ℤ) = ∑ r ∈ range 75, (kz c r - kz c0 r) ^ 2)
    (eW : (W : ℤ) = ∑ r ∈ range 75, (kz c r - kz C r) ^ 2) :
    Fac (vv c Y) ((67108864 * gN + (colN c * (8192 * pB 75) + W0 * pB 5775)) + (colN C * (8192 * pB 75) + q' * pB 5775))
      ((colN c0 * (8192 * pB 75) + q * pB 5775) + (67108864 * gN + (colN c * (8192 * pB 75) + W * pB 5775)))
      (68719476736 + (W0 + q) + (68719476736 + (W + q'))) := by
  obtain ⟨M, a, b, d⟩ := ball_mat c C q' Y eW
  obtain ⟨M0, a0, b0, d0⟩ := ball_mat c c0 q Y e0
  refine ⟨fun r s => M0 r s + (-1 : ℤ) * M r s, ?_, fun r _ s _ => ?_, ?_⟩
  · rw [ev_add, ev_smul, a, a0]; push_cast; ring
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, abs_one, one_mul]
    push_cast
    exact add_le_add (b0 r s) (b r s)
  · rw [U_add, U_smul, d, d0]
    unfold Pwr at h
    push_cast
    linarith

/-- A continuation with a fixed summand. -/
def shift (F : ℕ → ℕ → ℕ → Bool) (a b d : ℕ) : ℕ → ℕ → ℕ → Bool := fun P N B => F (P + a) (N + b) (B + d)

theorem oldS_shift {T : Tbl} {c1 c p : ℕ} {F : ℕ → ℕ → ℕ → Bool} {a b d : ℕ} : ∀ (n : ℕ) (l : List Sl) (P N B : ℕ),
    oldS T c1 c p F n l (P + a) (N + b) (B + d) = oldS T c1 c p (shift F a b d) n l P N B
  | 0, _, _, _, _ => rfl
  | n + 1, [], _, _, _ => rfl
  | n + 1, x :: l, P, N, B => by
    rw [oldS_succ, oldS_succ]
    simp only [frcN_eq, na, nm, ns, sl, shr, lane_L, e13]
    rw [← oldS_shift (F := F) (a := a) (b := b) (d := d) n l]
    rw [Nat.add_right_comm P a, Nat.add_right_comm N b, Nat.add_right_comm B d]

theorem oldT_ex (E : Env) (T : Tbl) (c t : ℕ) (h : Nat.beq t 0 = false) : ∃ n p A B D : ℕ, ∀ (F : ℕ → ℕ → ℕ → Bool) (P N B' : ℕ),
    oldT E T c t F P N B' = oldS T E.c1 c p F n E.l (Nat.add P A) (Nat.add N B) (Nat.add B' D) := by
  unfold oldT
  simp only [h, cond_false, frcN_eq]
  exact ⟨3, _, _, _, _, fun _ _ _ _ => rfl⟩

theorem oldT_shift {E : Env} {T : Tbl} {c t : ℕ} {F : ℕ → ℕ → ℕ → Bool} {a b d : ℕ} (P N B : ℕ) :
    oldT E T c t F (P + a) (N + b) (B + d) = oldT E T c t (shift F a b d) P N B := by
  rcases h : Nat.beq t 0 with _ | _
  · obtain ⟨n, p, A, B', D, e⟩ := oldT_ex E T c t h
    rw [e, e]
    simp only [Nat.add_eq]
    rw [Nat.add_right_comm P a A, Nat.add_right_comm N b B', Nat.add_right_comm B d D]
    exact oldS_shift n E.l _ _ _
  · unfold oldT
    simp only [h, cond_true, shift]

/-- The table part with a multiple of a further inequality split off. -/
theorem oldT_split {Y : Config} {l : List ℕ} {T : Tbl} {c t a k X XN XB P N B : ℕ} {F : ℕ → ℕ → ℕ → Bool} (hT : TabIn T l Y) (f : Fac (vv c Y) P N B)
    (g : Fac (vv c Y) X XN XB) (h : oldT (envOf l) T c t F (P + (a + k) * X) (N + (a + k) * XN) (B + (a + k) * XB) = true) :
    ∃ P' N' B', F (P' + a * X) (N' + a * XN) (B' + a * XB) = true ∧ Fac (vv c Y) P' N' B' := by
  have am : ∀ x, (a + k) * x = k * x + a * x := fun x => by ring
  rw [am, am, am, ← Nat.add_assoc P, ← Nat.add_assoc N, ← Nat.add_assoc B, oldT_shift] at h
  exact oldT_sound hT h (f.add (g.smul k))

/-- The two ends of a step for any numbers, so that the kernel never compares the large terms. -/
theorem oldB_ex {l : List ℕ} {T : Tbl} {c t P N B : ℕ} {F : ℕ → ℕ → ℕ → Bool} (z : Nat.beq t 0 = false) (h : oldB (envOf l) T c t F P N B = true) :
    F (P + t * (67108864 * gN + (colN c * (8192 * pB 75) + (dotN c c + dotN T.c T.c - 2 * dotN c T.c) * pB 5775)))
      (N + t * (colN T.c * (8192 * pB 75) + T.q * pB 5775)) (B + t * (68719476736 + (dotN c c + dotN T.c T.c - 2 * dotN c T.c + T.q))) = true := by
  unfold oldB at h
  simp only [z, cond_false, frcN_eq, na, nm, ns, sl, lane_L, e5935] at h
  exact h

theorem fin_ex {l : List ℕ} {c q P N B : ℕ} {s : Stp} (z : Nat.beq s.l 0 = false) (h : fin (envOf l) c q s P N B = true) :
    lst1 (envOf l) (P + s.t0 * (67108864 * gN) + s.l * (colN s.c * (8192 * pB 75) + s.q * pB 5775))
      (N + s.t0 * q * pB 5775 + s.l * (67108864 * gN + (colN c * (8192 * pB 75) + (dotN c c + dotN s.c s.c - 2 * dotN c s.c) * pB 5775)))
      (B + s.t0 * (67108864 + q) + s.l * (68719476736 + (dotN c c + dotN s.c s.c - 2 * dotN c s.c + s.q))) = true := by
  unfold fin at h
  simp only [frcN_eq, na, nm, ns, sl, lane_L, z, cond_false, e5935] at h
  have e : s.t0 * (67108864 * gN) = s.t0 * 67108864 * (envOf l).g := by rw [mul_assoc]; rfl
  rw [e]
  exact h

/-- The sum of the last three inequalities, for any numbers. -/
theorem sumV {v : ℕ → ℝ} {P N B P1 N1 B1 X XN XB Z ZN ZB A AN AB t l : ℕ} (f : Fac v P N B) (g : Fac v P1 N1 B1) (h : Fac v (X + Z) (XN + ZN) (XB + ZB))
    (eA : A = P + l * X + t * P1 + l * Z) (eN : AN = N + l * XN + t * N1 + l * ZN) (eB : AB = B + l * XB + t * B1 + l * ZB) : Fac v A AN AB := by
  have k := (f.add (g.smul t)).add (h.smul l)
  rw [eA, eN, eB]
  convert k using 1 <;> ring

/-- **The last step with a nearer table**: a contradiction. -/
theorem endV_sound {Y : Config} {l : List ℕ} {T : Tbl} {R : ℕ → Rg} {V : ℕ → ℕ → Bool} {c q lo hi : ℕ} {s : Stp} (S : Stat Y) (hR : ∀ r, RegSound (R r))
    (hT : TabIn T l Y) (hTB : InB T.c T.q Y) (hB : InB c q Y) (H : ∀ k s, l[k]? = some s → InS s (slot 48 lo k) (slot 48 hi k) Y)
    (hV : ∀ C Q, V C Q = true → Pwr T.c T.q C Q Y) (h : endV (envOf l) T R V lo hi s c q = true) : False := by
  have a1 := bt h
  have a2 := bt a1.1
  have a3 := bt a1.2
  have hp := hV _ _ a3.1
  have h := a3.2
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (nb a2.2)
  have hl := nb a2.1
  have z : Nat.beq s.l 0 = false := by
    rcases h : Nat.beq s.l 0 with _ | _
    · rfl
    · have := Nat.eq_of_beq_eq_true h; omega
  have z' : Nat.beq s.tr 0 = false := by
    rcases h : Nat.beq s.tr 0 with _ | _
    · rfl
    · have := Nat.eq_of_beq_eq_true h; omega
  unfold nxt at h
  have h1 := bt h
  obtain ⟨cu, ce, tp, tn, h2, h3⟩ := main_fac S hB h1.1 (hR _) h1.2
  simp only [frcN_eq, na, nm, sl, shr, lane_L, e10] at h2
  have h4 := bt h2
  have h5 := bt h4.1
  have f := (h3 _ _ rfl rfl (nb h5.1) (nb h5.2)).smul s.ta
  obtain ⟨P, N, B, g1, g2⟩ := slb_sound l 0 _ _ _ (by simpa using H) h4.2 f
  have g1 := oldB_ex z' g1
  rw [hk] at g1
  obtain ⟨P', N', B', g3, g4⟩ := oldT_split hT g2 (ball2_fac hTB (W_eq c T.c)) g1
  have g5 := fin_ex z g3
  exact lst1_sound g5 (sumV g4 (ball_fac hB) (pow_fac2 hp (W_eq c T.c) (W_eq c s.c)) rfl (by rw [Nat.mul_assoc]) rfl)

/-- **A leaf**, ordinary or with a nearer table. -/
theorem leafN_sound {Y : Config} {l : List ℕ} {T : Tbl} {R : ℕ → Rg} {G U : ℕ → ℕ → Bool} {L : Lf} (S : Stat Y) (hR : ∀ r, RegSound (R r)) (hT : TabIn T l Y)
    (hB : InB T.c T.q Y) (H : ∀ k s, l[k]? = some s → InS s (slot 48 L.lo k) (slot 48 L.hi k) Y) (hU : ∀ C Q, U C Q = true → Pwr T.c T.q C Q Y)
    (h : leafN (envOf l) T R G U L = true) : ∃ C Q, G C Q = true ∧ InB C Q Y := by
  unfold leafN at h
  rcases z : Nat.beq L.s.r 0 with _ | _
  · rw [z, cond_false] at h
    have h1 := bt h
    have h2 := bt h1.1
    have h3 := bt h1.2
    exact (fstV_sound hT hB (hU _ _ h3.1) (nb h2.1) (nb h2.2) H h3.2).elim
  · rw [z, cond_true] at h
    exact leaf_sound S hR hT hB H h
end T25.Ref.Cell

namespace T25.Start
open Finset CAP T25.Ref T25.Ref.Cert T25.Ref.Cell T25.Ref.Cell.K

/-! ### The ball of a table with the inequalities of the nearer tables -/

theorem inB_eq {C : ℕ} {Y : Config} : ∑ r ∈ range 75, (yc Y r - kz C r / 2 ^ 20) ^ 2 = mass (Y - rc C) := by
  rw [show 75 = 3 * 25 from rfl, sum_mul_range]
  unfold mass
  rw [← Fin.sum_univ_eq_sum_range]
  refine (sum_congr rfl fun i _ => ?_).symm
  have hi' := i.isLt
  rw [norm_xyz]
  have d1 : (i.val*3+1)/3 = i.val := by omega
  have d2 : (i.val*3+2)/3 = i.val := by omega
  simp [sum_range_succ, yc, co, kz, zz, kk, Nat.mul_comm, Fin.ofNat, d1, d2, rc, Nat.mod_eq_of_lt hi'] <;> rfl

theorem mass_unit {X Y : Config} (hx : ∀ i, ‖X i‖ = 1) (hy : ∀ i, ‖Y i‖ = 1) : mass (Y - X) ≤ 10 ^ 2 := by
  have h : ∀ i ∈ (univ : Finset (Fin 25)), ‖(Y - X) i‖ ^ 2 ≤ 4 := fun i _ => by
    have := norm_sub_le (Y i) (X i)
    rw [hx, hy] at this
    have h0 := norm_nonneg (Y i - X i)
    rw [Pi.sub_apply]; nlinarith
  unfold mass
  refine (sum_le_sum h).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin]; norm_num

/-- A small error of the centre changes the square of the distance by little. -/
theorem mass_shift {Y A B : Config} {δ m : ℝ} (h0 : 0 ≤ δ) (hd : mass (A - B) ≤ δ ^ 2) (hm : 0 ≤ m) (h : mass (Y - A) ≤ m ^ 2) :
    mass (Y - B) ≤ mass (Y - A) + 2 * m * δ + δ ^ 2 := by
  have p : 0 ≤ mass (Y - A) := sum_nonneg fun _ _ => sq_nonneg _
  have t := Target.mass_triangle (Real.sqrt_nonneg _) h0 (Real.sq_sqrt p).ge hd
  rw [sub_add_sub_cancel] at t
  have q : √(mass (Y - A)) ≤ m := Real.sqrt_le_iff.mpr ⟨hm, h⟩
  have := mul_le_mul_of_nonneg_right q h0
  have e := Real.sq_sqrt p
  nlinarith

theorem mass_comm (A B : Config) : mass (A - B) = mass (B - A) := sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; rw [norm_sub_rev]

variable {n : ℕ} {T : Tabs n} {t : Fin n}

/-- Every point of the start region of `t` that is not nearer to another table satisfies the inequality of the copy `C` with the number `Q`. -/
def Copy (T : Tabs n) (t : Fin n) (S : SD) (C Q : ℕ) : Prop := ∀ Y : Config, (∀ i, ‖Y i‖ = 1) → Glue.Near T.X T.R t Y → Pwr S.c S.q C Q Y

theorem Copy.mono {S : SD} {C Q Q' : ℕ} (h : Copy T t S C Q') (l : Q ≤ Q') : Copy T t S C Q := fun Y hY hn => by
  have a := h Y hY hn
  have : ((Q : ℕ) : ℝ) / 2 ^ 40 ≤ Q' / 2 ^ 40 := div_le_div_of_nonneg_right (Nat.cast_le.mpr l) (by positivity)
  unfold Pwr at a ⊢; linarith

theorem copy_tab {S : SD} (hx : (T.D t).x = S.x) (hs : startK S (T.D t).v = true) {s : Fin n} {z : Target.Cert} {C Q : ℕ}
    (h : Target.imageK z (T.D s).x C = true) (hq : nearK (T.r t) (T.r s) S.q (Nat.add S.dn 5) z.e Q = true) : Copy T t S C Q := by
  intro Y hY hn
  have cen := cen_mass (T.unit t) hx hs
  rw [inB_eq] at cen
  have img := Target.image_mass h (Target.enc_of_close (D := T.D s) fun i => tab_close (T.unit s i))
  set P : Config := Target.iso (Target.orth h) ∘ tabC (T.D s) ∘ Target.permE h with hP
  have uX : ∀ s i, ‖T.X s i‖ = 1 := fun s i => tab_unit (T.unit s i)
  have uP : ∀ i, ‖P i‖ = 1 := fun i => by rw [hP]; simp only [Function.comp_apply, LinearIsometryEquiv.norm_map]; exact uX s _
  have q1 := bt hq
  have q2 := bt q1.1
  have q3 := nb q1.2
  have n1 := nb q2.1
  have n2 := nb q2.2
  simp only [Nat.add_eq, Nat.mul_eq] at q3 n1
  have q3 : (((T.r t * T.r t * 1099511627776 + (13440000000000 * (S.dn + 5 + z.e) + Q * 10000000000) : ℕ)) : ℝ) ≤
    ((S.q * 10000000000 + T.r s * T.r s * 1099511627776 : ℕ) : ℝ) := Nat.cast_le.mpr q3
  have n1 : ((S.dn + 5 : ℕ) : ℝ) ≤ (1073741824 : ℕ) := Nat.cast_le.mpr n1
  have n2 : ((z.e : ℕ) : ℝ) ≤ (1073741824 : ℕ) := Nat.cast_le.mpr n2
  push_cast at q3 n1 n2
  set d1 : ℝ := ((S.dn : ℝ) + 5) / 2 ^ 34 with e1
  set d2 : ℝ := (z.e : ℝ) / 2 ^ 34 with e2
  have p1 : 0 ≤ d1 := by positivity
  have p2 : 0 ≤ d2 := by positivity
  have l1 : d1 ≤ 1 / 16 := by rw [e1, div_le_iff₀ (by positivity)]; norm_num; linarith
  have l2 : d2 ≤ 1 / 16 := by rw [e2, div_le_iff₀ (by positivity)]; norm_num; linarith
  -- the centre of the ball
  have a1 := mass_shift (Y := Y) p1 cen (by norm_num) (mass_unit (uX t) hY)
  -- the copy
  have b0 : mass (Y - rc C) ≤ (10 + d2) ^ 2 := by
    have := Target.mass_triangle (by norm_num) p2 (mass_unit uP hY) (by rw [mass_comm]; exact img)
    rwa [sub_add_sub_cancel] at this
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
  have e4 : T.R t - T.R s + 21 * (d1 + d2) ≤ S.q / 2 ^ 40 - Q / 2 ^ 40 := by
    unfold Tabs.R
    rw [e1, e2]
    have := div_le_div_of_nonneg_right q3 (by positivity : (0 : ℝ) ≤ 10000000000 * 2 ^ 40)
    refine le_of_sub_nonneg ((sub_nonneg.mpr this).trans (le_of_eq ?_))
    ring
  have m1 : 2 * 10 * d1 + d1 ^ 2 ≤ 21 * d1 := by nlinarith
  have m2 : 2 * (10 + d2) * d2 + d2 ^ 2 ≤ 21 * d2 := by nlinarith
  change mass (Y - T.X t) - _ ≤ _ at a3
  change mass (Y - rc S.c) ≤ mass (Y - T.X t) + _ + _ at a1
  linarith

/-- The last ball of a leaf has a goal: every minimizer in it is a copy of the critical configuration. -/
def GoalN (C Q : ℕ) : Prop := ∀ p, Critical p → ∀ Y, minimizes Y → InB C Q Y → Congruent Y (conf p)

theorem GoalN.mono {C Q Q' : ℕ} (h : GoalN C Q') (l : Q ≤ Q') : GoalN C Q := fun p cr Y hY hb => h p cr Y hY (inB_mono hb l)

/-- The goal of a ball inside the end ball: `E` is the table of the end ball, `r` its radius as for the other tables. -/
theorem goalN_end {E : Dat} (hu : ∀ i : Fin 25, unitOk E i = true) {r : ℕ}
    (he : ∀ p, Critical p → ∀ Y, minimizes Y → mass (Y - tabC E) ≤ ((r : ℝ) / 100000) ^ 2 → Congruent Y (conf p)) {z : Target.Cert} {C Q : ℕ}
    (h : Target.imageK z E.x C = true) (hr : Target.radiusK z Q r = true) : GoalN C Q := fun p cr Y hY hb => by
  obtain ⟨σ, O, l⟩ := Target.target_any hu h hr hb
  exact congruent_perm σ (Glue.congruent_iso O (he p cr _ (Glue.minimizes_iso (minimizes_perm hY σ) O) l))

/-- **A checked leaf** of the table `t`. -/
def AccN (T : Tabs n) (t : Fin n) (S : SD) (L : Lf) : Prop :=
  ∃ (R : ℕ → Rg) (G U : ℕ → ℕ → Bool), (∀ r, RegSound (R r)) ∧ (∀ C Q, G C Q = true → GoalN C Q) ∧ (∀ C Q, U C Q = true → Copy T t S C Q) ∧
    (leafN (envOf (rows S)) (tbl S) R G U L = true ∨ ∃ v, leafV (envOf (rows S)) (tbl S) R U L v = true)

/-- The test by a list of balls. -/
theorem any_list {A : ℕ → ℕ → Prop} (mono : ∀ {C Q Q'}, A C Q' → Q ≤ Q' → A C Q) {tg : List (ℕ × ℕ)} (h : ∀ x ∈ tg, A x.1 x.2) (C Q : ℕ)
    (g : (tg.any fun p => Nat.beq C p.1 && Nat.ble Q p.2) = true) : A C Q := by
  obtain ⟨p, hp, e⟩ := List.any_eq_true.mp g
  have e := bt e
  rw [Nat.eq_of_beq_eq_true e.1]
  exact mono (h p hp) (nb e.2)

/-- The list of the leaves of a module. -/
theorem accN_group {S : SD} {B : Tbl} {ss : List ℕ} {R : ℕ → Rg} {G U : ℕ → ℕ → Bool} {Ls : List Lf} (h : envK ss (fun E => Ls.all (leafN E B R G U)) = true)
    (eT : B = tbl S) (es : ss = rows S) (hR : ∀ r, RegSound (R r)) (hG : ∀ C Q, G C Q = true → GoalN C Q) (hU : ∀ C Q, U C Q = true → Copy T t S C Q) :
    ∀ L ∈ Ls, AccN T t S L := fun L hL => by
  rw [envK_eq, eT, es] at h
  exact ⟨R, G, U, hR, hG, hU, Or.inl (List.all_eq_true.mp h L hL)⟩

/-- The same for the leaves that end with a nearer table after region steps. -/
theorem accV_group {S : SD} {B : Tbl} {ss : List ℕ} {R : ℕ → Rg} {U : ℕ → ℕ → Bool} {Ls : List (Lf × Stp)} (h : envK ss (fun E => Ls.all fun p => leafV E B R U p.1 p.2) = true)
    (eT : B = tbl S) (es : ss = rows S) (hR : ∀ r, RegSound (R r)) (hU : ∀ C Q, U C Q = true → Copy T t S C Q) :
    ∀ L ∈ Ls.map Prod.fst, AccN T t S L := fun L hL => by
  rw [envK_eq, eT, es] at h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hL
  exact ⟨R, fun _ _ => false, U, hR, fun _ _ h => absurd h Bool.false_ne_true, hU, Or.inr ⟨p.2, List.all_eq_true.mp h p hp⟩⟩

/-- The leaf of a point of the start region. -/
theorem leaf_of_start {S : SD} {Y : Config} (I : In S Y) {cov : CovData} {lo hi : ℕ} {Ls : List Lf} (hc : covDataK cov (lanes lo) (lanes hi) = true)
    (hr : rootK S.lo S.hi lo hi = true) (hk : linkK S.lo S.hi cov.leaves Ls = true) :
    ∃ L ∈ Ls, ∀ k s, (rows S)[k]? = some s → InS s (slot 48 L.lo k) (slot 48 L.hi k) Y := by
  let s3 : Fin 3 → ℕ := ![S.r0.s, S.r1.s, S.r2.s]
  have b0 := I.slab 0 S.r0.s rfl
  have b1 := I.slab 1 S.r1.s rfl
  have b2 := I.slab 2 S.r2.s rfl
  have g0 := I.slab 3 S.g0 rfl
  have g1 := I.slab 4 S.g1 rfl
  have g2 := I.slab 5 S.g2 rfl
  have r1 := bt (bt hr).1
  have r2 := bt (bt hr).2
  have up : ∀ {s a b a' b' : ℕ}, InS s a b Y → a' ≤ a → b ≤ b' → InS s a' b' Y := fun h l1 l2 => by
    have l1 : ((_ : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr l1
    have l2 : ((_ : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr l2
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have b0 := up b0 (nb r1.1) (nb r2.1)
  have b1 := up b1 (nb (bt r1.2).1) (nb (bt r2.2).1)
  have b2 := up b2 (nb (bt r1.2).2) (nb (bt r2.2).2)
  have box : Cell.K.InBox (lanes lo) (lanes hi) fun i => 2 ^ 20 * ∑ r ∈ range 75, (kz (s3 i) r : ℝ) * yc Y r := fun i => by
    fin_cases i
    · exact ⟨by have := b0.1; change ((slot 48 lo 0 : ℕ) : ℝ) ≤ 2 ^ 20 * ∑ r ∈ range 75, (kz S.r0.s r : ℝ) * yc Y r + 2 ^ 47; linarith,
        by have := b0.2; change 2 ^ 20 * ∑ r ∈ range 75, (kz S.r0.s r : ℝ) * yc Y r + 2 ^ 47 ≤ ((slot 48 hi 0 : ℕ) : ℝ); linarith⟩
    · exact ⟨by have := b1.1; change ((slot 48 lo 1 : ℕ) : ℝ) ≤ 2 ^ 20 * ∑ r ∈ range 75, (kz S.r1.s r : ℝ) * yc Y r + 2 ^ 47; linarith,
        by have := b1.2; change 2 ^ 20 * ∑ r ∈ range 75, (kz S.r1.s r : ℝ) * yc Y r + 2 ^ 47 ≤ ((slot 48 hi 1 : ℕ) : ℝ); linarith⟩
    · exact ⟨by have := b2.1; change ((slot 48 lo 2 : ℕ) : ℝ) ≤ 2 ^ 20 * ∑ r ∈ range 75, (kz S.r2.s r : ℝ) * yc Y r + 2 ^ 47; linarith,
        by have := b2.2; change 2 ^ 20 * ∑ r ∈ range 75, (kz S.r2.s r : ℝ) * yc Y r + 2 ^ 47 ≤ ((slot 48 hi 2 : ℕ) : ℝ); linarith⟩
  obtain ⟨q, hq, hb⟩ := covData_sound cov hc box
  have k := bt (List.all_eq_true.mp hk q hq)
  obtain ⟨L, hL, e⟩ := List.any_eq_true.mp k.2
  have e1 := Nat.eq_of_beq_eq_true (bt e).1
  have e2 := Nat.eq_of_beq_eq_true (bt e).2
  have k1 := bt (bt k.1).1
  have k2 := bt (bt k.1).2
  have hb0 := hb 0
  have hb1 := hb 1
  have hb2 := hb 2
  refine ⟨L, hL, ?_⟩
  intro k s hk
  rw [e1, e2]
  rcases k with _ | _ | _ | _ | _ | _ | k
  · cases hk
    exact ⟨by have : ((slot 48 q.1 0 : ℕ) : ℝ) ≤ 2 ^ 20 * ∑ r ∈ range 75, (kz S.r0.s r : ℝ) * yc Y r + 2 ^ 47 := hb0.1
              linarith,
      by have : 2 ^ 20 * ∑ r ∈ range 75, (kz S.r0.s r : ℝ) * yc Y r + 2 ^ 47 ≤ ((slot 48 q.2 0 : ℕ) : ℝ) := hb0.2
         linarith⟩
  · cases hk
    exact ⟨by have : ((slot 48 q.1 1 : ℕ) : ℝ) ≤ 2 ^ 20 * ∑ r ∈ range 75, (kz S.r1.s r : ℝ) * yc Y r + 2 ^ 47 := hb1.1
              linarith,
      by have : 2 ^ 20 * ∑ r ∈ range 75, (kz S.r1.s r : ℝ) * yc Y r + 2 ^ 47 ≤ ((slot 48 q.2 1 : ℕ) : ℝ) := hb1.2
         linarith⟩
  · cases hk
    exact ⟨by have : ((slot 48 q.1 2 : ℕ) : ℝ) ≤ 2 ^ 20 * ∑ r ∈ range 75, (kz S.r2.s r : ℝ) * yc Y r + 2 ^ 47 := hb2.1
              linarith,
      by have : 2 ^ 20 * ∑ r ∈ range 75, (kz S.r2.s r : ℝ) * yc Y r + 2 ^ 47 ≤ ((slot 48 q.2 2 : ℕ) : ℝ) := hb2.2
         linarith⟩
  · cases hk; exact up g0 (nb k1.1) (nb k2.1)
  · cases hk; exact up g1 (nb (bt k1.2).1) (nb (bt k2.2).1)
  · cases hk; exact up g2 (nb (bt k1.2).2) (nb (bt k2.2).2)
  · simp [rows] at hk

/-- **The ball of a table.** -/
theorem ballN_of_leaves (sep : Sep) {S : SD} {P : PSD.Params} {cols m c : ℕ} {R2 : ℝ} (K : TabOk (T.D t) P cols S.g m c R2 (fun _ => 5700) (fun _ => 20000))
    (hx : (T.D t).x = S.x) (hla : (T.D t).la = S.lam + 1100) (hp : (T.D t).W.kap = S.pen) (hs : startK S (T.D t).v = true) (hR : ((S.rn : ℝ) / 100000) ^ 2 ≤ R2)
    (hrn : T.r t ≤ S.rn) {cov : CovData} {lo hi : ℕ} {Ls : List Lf} (hc : covDataK cov (lanes lo) (lanes hi) = true)
    (hr : rootK S.lo S.hi lo hi = true) (hk : linkK S.lo S.hi cov.leaves Ls = true) (hl : ∀ L ∈ Ls, AccN T t S L) : Glue.StepN T.X T.R t := by
  intro p cr Y hY hm hn
  have hm' : mass (Y - tabC (T.D t)) ≤ ((S.rn : ℝ) / 100000) ^ 2 := hm.trans (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hrn) (by positivity)) 2)
  obtain ⟨Q, l, I⟩ := start' sep K hx hla hp hs hR hY hm'
  have hn' : Glue.Near T.X T.R t (Q ∘ Y) := fun s σ O => by
    have a := hn s σ (Q.trans O)
    have e : (Q.trans O) ∘ Y ∘ σ = O ∘ (Q ∘ Y) ∘ σ := rfl
    rw [e] at a
    exact (sub_le_sub_right l _).trans a
  obtain ⟨L, hL, H⟩ := leaf_of_start I hc hr hk
  obtain ⟨R, G, U, hR, hG, hU, h⟩ := hl L hL
  have hU' : ∀ C q, U C q = true → Pwr (tbl S).c (tbl S).q C q (Q ∘ Y) := fun C q h => hU C q h (Q ∘ Y) I.min.1.2 hn'
  rcases h with h | ⟨v, h⟩
  · obtain ⟨C, Qr, c1, c2⟩ := leafN_sound I.st hR I.tab I.ball H hU' h
    exact Glue.congruent_iso Q (hG C Qr c1 p cr (Q ∘ Y) I.min c2)
  · obtain ⟨C, Qr, c1, c2⟩ := leaf_sound I.st hR I.tab I.ball H h
    exact (endV_sound I.st hR I.tab I.ball c2 H hU' c1).elim

/-- **The main theorem from the parts**: the known statements, the hulls, the way of every remaining hull into the balls of the tables, the balls. -/
theorem thomson25_of_tabsN (T : Tabs n) {FL : List ℕ} (known : Known) (hulls : Known → SHull FL)
    (near : Known → ∀ r ∈ FL, SNear (Glue.Balls T.X T.R) r) (ball : Sep → ∀ t, Glue.StepN T.X T.R t) : Thm25 :=
  thomson25_of (Dom := Glue.Balls T.X T.R) (FL := FL) ⟨known, hulls, near, Glue.endsN (ball fun Y hY i j h => by
    have := (known.s07 Y hY).2 i j h; norm_num at this ⊢; exact this)⟩
end T25.Start
#print axioms T25.Start.ballN_of_leaves
#print axioms T25.Start.thomson25_of_tabsN
