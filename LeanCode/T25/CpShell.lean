import T25.CpKind
import T25.CpShellK
import T25.BallNear

/-! **The shells of a table**: a comparison on a shell `a ≤ |Y - X| ^ 2 ≤ b` shows that it contains no minimizer whose nearest table is this one. -/

namespace T25.Ref.Cell
open Finset CAP T25.Pd T25.Start T25.Ref.Cert
variable {n : ℕ} {T : Tabs n} {t : Fin n}

/-- Every configuration that is not nearer to another table satisfies the inequality of the copy `C` with the number `Q`. -/
def CopyC (T : Tabs n) (t : Fin n) (c q C Q : ℕ) : Prop :=
  ∀ Y : Config, (∀ i, ‖Y i‖ = 1) → mass (Y - T.X t) ≤ 1 / 2 → Glue.Near T.X T.R t Y → Pwr c q C Q Y

/-- The rounded points of a table. -/
theorem cen_sum {D : Dat} {c dn : ℕ} (hu : ∀ i : Fin 25, unitOk D i = true) (h : Nat.ble (ssq (Start.dl D.x c) 75) (Nat.mul dn dn) = true) :
    ∑ r ∈ range 75, (yc (tabC D) r - (kz c r : ℝ) / 2 ^ 20) ^ 2 ≤ (((dn : ℝ) + 5) / 2 ^ 34) ^ 2 := by
  have rs := raw_sum hu
  have d1 : ((ssq (Start.dl D.x c) 75 : ℕ) : ℝ) ≤ (dn : ℝ) ^ 2 := by rw [pow_two]; exact_mod_cast nb h
  rw [ssq_eq] at d1
  have d1 : ∑ r ∈ range 75, ((xr D.x r : ℝ) / 2 ^ 34 - (kz c r : ℝ) / 2 ^ 20) ^ 2 ≤ ((dn : ℝ) / 2 ^ 34) ^ 2 := by
    have e : ∑ r ∈ range 75, ((xr D.x r : ℝ) / 2 ^ 34 - (kz c r : ℝ) / 2 ^ 20) ^ 2 = (∑ r ∈ range 75, (Start.dl D.x c r : ℝ) ^ 2) / 2 ^ 68 := by
      rw [sum_div]
      refine sum_congr rfl fun r _ => ?_
      have : (Start.dl D.x c r : ℝ) = xr D.x r - 16384 * kz c r := by
        change ((xr D.x r - 16384 * kz c r : ℤ) : ℝ) = _; push_cast; ring
      rw [this]; ring
    rw [e, div_pow]
    exact (div_le_div_of_nonneg_right d1 (by positivity)).trans (le_of_eq (by ring))
  have := tri (by positivity) (by positivity) rs d1
  have e : ∑ r ∈ range 75, (yc (tabC D) r - (xr D.x r : ℝ) / 2 ^ 34 + ((xr D.x r : ℝ) / 2 ^ 34 - (kz c r : ℝ) / 2 ^ 20)) ^ 2 =
      ∑ r ∈ range 75, (yc (tabC D) r - (kz c r : ℝ) / 2 ^ 20) ^ 2 := sum_congr rfl fun r _ => by ring
  rw [e] at this
  exact this.trans (le_of_eq (by ring))

theorem copyC_tab {c q dn : ℕ} (hc : Nat.ble (ssq (Start.dl (T.D t).x c) 75) (Nat.mul dn dn) = true) {s : Fin n} {z : Target.Cert} {C Q : ℕ}
    (h : Target.imageK z (T.D s).x C = true) (hq : nearS (T.r t) (T.r s) c C q (Nat.add dn 5) z.e Q = true) : CopyC T t c q C Q := by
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
  have q3 : (((T.r t * T.r t * 1099511627776 + (1600000000000 * (dn + 5 + z.e) + Q * 10000000000) : ℕ)) : ℝ) ≤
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
  have w0 : mass (rc c - rc C) ≤ (1 / 2 : ℝ) ^ 2 := by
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
    have : ((cpW c C : ℕ) : ℝ) ≤ (274877906944 : ℕ) := Nat.cast_le.mpr q4
    refine this.trans ?_
    norm_num
  have cen' : mass (T.X t - rc c) ≤ d1 ^ 2 := cen
  have b0 : mass (Y - rc C) ≤ (71 / 100 + d1 + 1 / 2) ^ 2 := by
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
  have e4 : T.R t - T.R s + 5 / 2 * (d1 + d2) ≤ q / 2 ^ 40 - Q / 2 ^ 40 := by
    unfold Tabs.R
    rw [e1, e2]
    have := div_le_div_of_nonneg_right q3 (by positivity : (0 : ℝ) ≤ 10000000000 * 2 ^ 40)
    refine le_of_sub_nonneg ((sub_nonneg.mpr this).trans (le_of_eq ?_))
    ring
  have l3 : d1 ≤ 1 / 200 := by rw [e1, div_le_iff₀ (by positivity)]; norm_num; linarith
  have l4 : d2 ≤ 1 / 200 := by rw [e2, div_le_iff₀ (by positivity)]; norm_num; linarith
  have m1 : 2 * (71 / 100) * d1 + d1 ^ 2 ≤ 5 / 2 * d1 := by
    have := mul_le_mul_of_nonneg_right l3 p1
    rw [pow_two]; linarith
  have m2 : 2 * (71 / 100 + d1 + 1 / 2) * d2 + d2 ^ 2 ≤ 5 / 2 * d2 := by
    have a := mul_le_mul_of_nonneg_right l3 p2
    have b := mul_le_mul_of_nonneg_right l4 p2
    have e : 2 * (71 / 100 + d1 + 1 / 2) * d2 + d2 ^ 2 = 121 / 50 * d2 + 2 * (d1 * d2) + d2 * d2 := by ring
    rw [e]; linarith
  change mass (Y - T.X t) - _ ≤ _ at a3
  change mass (Y - rc c) ≤ mass (Y - T.X t) + _ + _ at a1
  linarith


theorem CopyC.mono {c q C Q Q' : ℕ} (h : CopyC T t c q C Q') (l : Q ≤ Q') : CopyC T t c q C Q := fun Y hY hh hn => by
  have a := h Y hY hh hn
  have : ((Q : ℕ) : ℝ) / 2 ^ 40 ≤ Q' / 2 ^ 40 := div_le_div_of_nonneg_right (Nat.cast_le.mpr l) (by positivity)
  unfold Pwr at a ⊢; linarith
end T25.Ref.Cell

namespace T25.Start
open Finset CAP T25.Pd T25.Ref T25.Ref.Cert T25.Ref.Cell
open scoped RealInnerProductSpace
variable {n : ℕ} {T : Tabs n} {t : Fin n}

/-- A minimizer with `|Y - X| ^ 2 ≤ ρ` whose nearest table is `t` is a copy of the critical configuration. -/
def StepA (T : Tabs n) (t : Fin n) (ρ : ℝ) : Prop :=
  ∀ p, Critical p → ∀ Y, minimizes Y → mass (Y - T.X t) ≤ ρ → Glue.Near T.X T.R t Y → Congruent Y (conf p)

theorem StepA.toN (h : StepA T t (T.R t)) : Glue.StepN T.X T.R t := h
theorem StepA.mono {ρ ρ' : ℝ} (h : StepA T t ρ') (l : ρ ≤ ρ') : StepA T t ρ := fun p cr Y hY hm hn => h p cr Y hY (hm.trans l) hn
/-- The ball with the same differences of the powers. -/
theorem StepA.of_ball {T' : Tabs n} (hD : T'.D = T.D) {k : ℝ} (hr : ∀ s, T'.R s = T.R s + k) (h : Glue.StepN T'.X T'.R t) : StepA T t (T'.R t) := fun p cr Y hY hm hn => by
  have hX : T'.X = T.X := by funext s; unfold Tabs.X; rw [hD]
  refine h p cr Y hY (by rw [hX]; exact hm) fun s σ Q => ?_
  have := hn s σ Q
  rw [hX, hr, hr]; linarith

theorem conS_eq {D : Dat} {K : ℕ} : pairSum (fun i j => ((slot 34 K (cls D i j) : ℕ) : ℝ) / 2 ^ 34) = ((conS D K : ℕ) : ℝ) / 2 ^ 34 := by
  unfold pairSum conS
  rw [sm_eq, sum_range, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sm_eq, sum_range, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · rw [if_pos h, show Nat.blt i j = true from Nat.blt_eq.mpr h]; rfl
  · rw [if_neg h, show Nat.blt i j = false from Bool.eq_false_iff.mpr fun c => h (Nat.blt_eq.mp c)]; simp

set_option maxHeartbeats 1600000 in
/-- A shell, or a whole ball if the inner radius is zero. -/
theorem shell_core (sep : Sep) {E : Xt} {P : PSD.Params} {cols g m K la : ℕ} {R2 : ℝ} {s : Sh} {l : Lin}
    (H : TabX (T.D t) E P cols g m K R2 (fun _ => 5700) (fun _ => 20000)) (h : shellK (T.D t) E K g la s l = true) (hR : (l.b : ℝ) / 2 ^ 20 ≤ R2)
    (hI : ∀ p ∈ l.I, CopyC T t s.c s.q p.C p.Q) (hW : ∀ p ∈ l.W, (∀ k ∈ p.L, CopyC T t s.c s.q k.C k.Q) ∧ ∀ k ∈ p.L', CopyC T t s.c s.q k.C k.Q)
    (inner : l.a = 0 ∨ StepA T t ((l.a : ℝ) / 2 ^ 20)) : StepA T t ((l.b : ℝ) / 2 ^ 20) := by
  intro p cr Y hY hm hn
  have b1 := bt h
  have b2 := bt b1.1
  have b3 := bt b2.1
  have b4 := bt b2.2
  have b5 := bt b1.2
  have b6 := bt b5.1
  have b7 := bt b5.2
  have b8 := bt b7.1
  have b9 := bt b7.2
  have b10 := bt b9.2
  have hu := H.unit
  have pr : ∀ i j : Fin 25, pairOk (T.D t).x s.m i j = true := fun i j => al_sound (al_sound b3.1 i.isLt) j.isLt
  have he : ∀ i : Fin 25, er s.m i ≤ s.e := fun i => nb (al_sound b3.2 i.isLt)
  have hE : (s.E : ℝ) / 2 ^ 41 ≤ energy (tabC (T.D t)) :=
    (div_le_div_of_nonneg_right (by exact_mod_cast nb b4.1) (by positivity)).trans (en_le hu pr)
  change mass (Y - tabC (T.D t)) ≤ _ at hm
  obtain ⟨Q, lq, nr⟩ := H.near hY.1.2 (stationary_of_minimizes hY) (hm.trans hR) fun i j hij => ⟨by
      have := sep Y hY i j hij.ne; norm_num at this ⊢; exact this.le, by
      have := norm_sub_le (Y i) (Y j)
      rw [hY.1.2, hY.1.2] at this; unfold chord; norm_num at this ⊢; exact this⟩
  have hQ := Glue.minimizes_iso hY Q
  have hn' : Glue.Near T.X T.R t (Q ∘ Y) := fun s σ O => by
    have a := hn s σ (Q.trans O)
    have e : (Q.trans O) ∘ Y ∘ σ = O ∘ (Q ∘ Y) ∘ σ := rfl
    rw [e] at a
    exact (sub_le_sub_right lq _).trans a
  by_contra cg
  have far : (l.a : ℝ) / 2 ^ 20 ≤ mass (Q ∘ Y - tabC (T.D t)) := by
    rcases inner with z | inner
    · rw [z, Nat.cast_zero, zero_div]; exact sum_nonneg fun _ _ => by positivity
    · by_contra far
      exact cg (Glue.congruent_iso Q (inner p cr (Q ∘ Y) hQ (not_le.mp far).le hn'))
  have eU := hY.energy_lt_U
  have hm := lq.trans hm
  have dn1 : ((s.dn : ℕ) : ℝ) ≤ (262139 : ℕ) := Nat.cast_le.mpr (nb b6.2)
  have cen := (cen_sum hu b6.1).trans (pow_le_pow_left₀ (by positivity) (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast at dn1; norm_num; linarith : ((s.dn : ℝ) + 5) / 2 ^ 34 ≤ 1 / 2 ^ 16) 2)
  have hh : mass (Q ∘ Y - T.X t) ≤ 1 / 2 := hm.trans (hR.trans H.r2)
  have ex := linX_sound b10.1 cen (fun p hp => hI p hp (Q ∘ Y) hQ.1.2 hh hn')
    (fun p hp => ⟨fun k hk => (hW p hp).1 k hk (Q ∘ Y) hQ.1.2 hh hn', fun k hk => (hW p hp).2 k hk (Q ∘ Y) hQ.1.2 hh hn'⟩) far hm
  -- the radius
  have hRR : mass (Q ∘ Y - tabC (T.D t)) ≤ ((l.R : ℝ) / 2 ^ 20) ^ 2 := by
    have k := bt (bt (bt (bt (bt b10.1).1).2).2).2
    have k := nb (bt k.2).2
    have k : ((l.b * 1048576 : ℕ) : ℝ) ≤ ((l.R * l.R : ℕ) : ℝ) := Nat.cast_le.mpr k
    refine hm.trans ?_
    push_cast at k
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num at k ⊢; linarith
  -- the force
  have f1 : ((ssq (fun r => hr (T.D t).x s.m (Nat.div r 3) (Nat.mod r 3)) 75 : ℕ) : ℝ) ≤ (s.F : ℝ) ^ 2 := by rw [pow_two]; exact_mod_cast nb b4.2
  rw [ssq_eq] at f1
  have f1 : ∑ r ∈ range 75, ((hr (T.D t).x s.m (r / 3) (r % 3) : ℝ) / 2 ^ 75) ^ 2 ≤ ((s.F : ℝ) / 2 ^ 75) ^ 2 := by
    have e : ∑ r ∈ range 75, ((hr (T.D t).x s.m (r / 3) (r % 3) : ℝ) / 2 ^ 75) ^ 2 =
        (∑ r ∈ range 75, (hr (T.D t).x s.m (Nat.div r 3) (Nat.mod r 3) : ℝ) ^ 2) / (2 ^ 75) ^ 2 := by
      rw [sum_div]; exact sum_congr rfl fun r _ => by rw [div_pow]; rfl
    rw [e, div_pow]
    exact div_le_div_of_nonneg_right f1 (by positivity)
  have f2 := force_sum hu pr he
  have f3 := tri (by positivity) (by positivity) f1 f2
  have e3 : ∑ r ∈ range 75, ((hr (T.D t).x s.m (r / 3) (r % 3) : ℝ) / 2 ^ 75 + (yc (force (tabC (T.D t))) r - (hr (T.D t).x s.m (r / 3) (r % 3) : ℝ) / 2 ^ 75)) ^ 2 =
      ∑ r ∈ range 75, yc (force (tabC (T.D t))) r ^ 2 := sum_congr rfl fun r _ => by ring
  rw [e3] at f3
  have f5 : ∑ r ∈ range 75, yc (Q ∘ Y - tabC (T.D t)) r ^ 2 ≤ ((l.R : ℝ) / 2 ^ 20) ^ 2 := by rw [sum_sq_yc]; exact hRR
  have f4 := (abs_le.mp (cs (by positivity) (by positivity) f3 f5)).1
  rw [sum_inner_yc] at f4
  -- the numbers
  have la0 : TabOk.lam (T.D t) = (la : ℝ) / 2 ^ 20 := by
    unfold TabOk.lam; rw [of_decide_eq_true b8.1]
    change ((((la + 1100 : ℕ) : ℤ) : ℝ) - 1100) / 2 ^ 20 = _
    push_cast; ring
  have pe0 : TabOk.pen (T.D t) = 0 := by unfold TabOk.pen; rw [of_decide_eq_true b8.2]; simp
  rw [la0, pe0, zero_mul, add_zero, conS_eq] at nr
  have cC : ((conS (T.D t) K : ℕ) : ℝ) ≤ (s.C : ℕ) := Nat.cast_le.mpr (nb b9.1)
  have fin := Nat.blt_eq.mp b10.2
  have fin : ((wiH l.W * 36028797018963968000000000 + s.C * 2305843009213693952000000000 + ((100 + g) * (s.F + 5 * s.e) * l.R * 10000000 +
      (100 + 2 * g) * 96584184980498881362665049953931362304) : ℕ) : ℝ) <
      ((la * l.a * 36028797018963968000000000 + l.T * l.a * l.b * 34359738368000000000 + (100 + 2 * g) * s.E * 180143985094819840000000 : ℕ) : ℝ) := Nat.cast_lt.mpr fin
  push_cast at fin
  have g1 : (0 : ℝ) ≤ 1 + 2 * ((g : ℝ) / 100) := by positivity
  have u1 : energy Y - energy (tabC (T.D t)) ≤ 2438127603 / 10 ^ 7 - (s.E : ℝ) / 2 ^ 41 := by unfold U at eU; norm_num at eU ⊢; linarith
  have v1 := mul_le_mul_of_nonneg_left u1 g1
  have v2 := mul_le_mul_of_nonneg_left f4 (by positivity : (0 : ℝ) ≤ 1 + (g : ℝ) / 100)
  have v3 := mul_le_mul_of_nonneg_left far (by positivity : (0 : ℝ) ≤ (la : ℝ) / 2 ^ 20)
  have v4 := div_le_div_of_nonneg_right cC (by positivity : (0 : ℝ) ≤ 2 ^ 34)
  rw [← sub_pos] at fin
  have fin := div_pos fin (by positivity : (0 : ℝ) < 2 ^ 95 * 10 ^ 9)
  have id : ((la : ℝ) * l.a * 36028797018963968000000000 + l.T * l.a * l.b * 34359738368000000000 + (100 + 2 * g) * s.E * 180143985094819840000000 -
      (((wiH l.W : ℕ) : ℝ) * 36028797018963968000000000 + s.C * 2305843009213693952000000000 + ((100 + g) * (s.F + 5 * s.e) * l.R * 10000000 +
      (100 + 2 * g) * 96584184980498881362665049953931362304))) / (2 ^ 95 * 10 ^ 9) =
      (la : ℝ) / 2 ^ 20 * ((l.a : ℝ) / 2 ^ 20) + (l.T : ℝ) * l.a * l.b / 2 ^ 60 - ((wiH l.W : ℕ) : ℝ) / 2 ^ 40 - (s.C : ℝ) / 2 ^ 34 -
        (1 + (g : ℝ) / 100) * (((s.F : ℝ) / 2 ^ 75 + 5 * ((s.e : ℝ) / 2 ^ 75)) * ((l.R : ℝ) / 2 ^ 20)) -
        (1 + 2 * ((g : ℝ) / 100)) * (2438127603 / 10 ^ 7 - (s.E : ℝ) / 2 ^ 41) := by ring
  rw [id] at fin
  linarith

/-- **A shell**: the statement for the smaller ball gives that for the larger ball. -/
theorem shell_step (sep : Sep) {E : Xt} {P : PSD.Params} {cols g m K la : ℕ} {R2 : ℝ} {s : Sh} {l : Lin}
    (H : TabX (T.D t) E P cols g m K R2 (fun _ => 5700) (fun _ => 20000)) (h : shellK (T.D t) E K g la s l = true) (hR : (l.b : ℝ) / 2 ^ 20 ≤ R2)
    (hI : ∀ p ∈ l.I, CopyC T t s.c s.q p.C p.Q) (hW : ∀ p ∈ l.W, (∀ k ∈ p.L, CopyC T t s.c s.q k.C k.Q) ∧ ∀ k ∈ p.L', CopyC T t s.c s.q k.C k.Q)
    (inner : StepA T t ((l.a : ℝ) / 2 ^ 20)) : StepA T t ((l.b : ℝ) / 2 ^ 20) := shell_core sep H h hR hI hW (Or.inr inner)

/-- **A whole ball by one comparison**: the energy of the table is larger than that of the critical configuration, and this difference pays all constants. -/
theorem ball_step (sep : Sep) {E : Xt} {P : PSD.Params} {cols g m K la : ℕ} {R2 : ℝ} {s : Sh} {l : Lin}
    (H : TabX (T.D t) E P cols g m K R2 (fun _ => 5700) (fun _ => 20000)) (h : shellK (T.D t) E K g la s l = true) (hR : (l.b : ℝ) / 2 ^ 20 ≤ R2)
    (hI : ∀ p ∈ l.I, CopyC T t s.c s.q p.C p.Q) (hW : ∀ p ∈ l.W, (∀ k ∈ p.L, CopyC T t s.c s.q k.C k.Q) ∧ ∀ k ∈ p.L', CopyC T t s.c s.q k.C k.Q)
    (h0 : l.a = 0) : StepA T t ((l.b : ℝ) / 2 ^ 20) := shell_core sep H h hR hI hW (Or.inl h0)
end T25.Start
#print axioms T25.Start.shell_step
#print axioms T25.Start.ball_step
