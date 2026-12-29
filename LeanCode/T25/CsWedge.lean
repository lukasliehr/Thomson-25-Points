import T25.CsShell

/-! # Shells by wedges
A shell is cut into parts by half planes through the table. The condition of a half plane is the inequality of a copy (`Pwr`), so the kernel test `shellNS` and the theorem
`linXS_sound` are used without a change. All parts speak about the same configuration in the frame of the table (`align_near`), so no symmetry of the table is needed. -/

namespace T25.Start
open Finset CAP T25.Pd T25.Ref T25.Ref.Cert T25.Ref.Cell
variable {n : ℕ} {T : Tabs n} {t : Fin n}

/-- `StepA` for the configurations in the frame of the table that satisfy `w`. -/
def StepW (T : Tabs n) (t : Fin n) (w : Config → Prop) (ρ : ℝ) : Prop :=
  ∀ p, Critical p → ∀ Y, minimizes Y → Gauge (T.X t) (Y - T.X t) → mass (Y - T.X t) ≤ ρ → Glue.Near T.X T.R t Y → w Y → Congruent Y (conf p)

/-- The inequality of a copy, or of a half plane, for the configurations that satisfy `w`. -/
def CopyW (T : Tabs n) (t : Fin n) (w : Config → Prop) (c q C Q : ℕ) : Prop :=
  ∀ Y : Config, (∀ i, ‖Y i‖ = 1) → mass (Y - T.X t) ≤ 1 / 2 → Glue.Near T.X T.R t Y → w Y → Pwr c q C Q Y

theorem _root_.T25.Ref.Cell.CopyC.toW {w : Config → Prop} {c q C Q : ℕ} (h : CopyC T t c q C Q) : CopyW T t w c q C Q := fun Y a b d _ => h Y a b d
theorem CopyW.of {w : Config → Prop} {c q C Q : ℕ} (h : ∀ Y, w Y → Pwr c q C Q Y) : CopyW T t w c q C Q := fun Y _ _ _ d => h Y d

/-- **Parts that cover everything** give the whole. -/
theorem StepA.of_parts {ι : Type*} {ρ : ℝ} (w : ι → Config → Prop) (cov : ∀ Y, ∃ k, w k Y) (h : ∀ k, StepW T t (w k) ρ) : StepA T t ρ := by
  intro p cr Y hY hm hn
  obtain ⟨Q, G, lq⟩ := align_near (X := T.X t) (fun i => tab_unit (T.unit t i)) hY.1.2
  have hn' : Glue.Near T.X T.R t (Q ∘ Y) := fun s σ O => by
    have a := hn s σ (Q.trans O)
    have e : (Q.trans O) ∘ Y ∘ σ = O ∘ (Q ∘ Y) ∘ σ := rfl
    rw [e] at a
    exact (sub_le_sub_right lq _).trans a
  obtain ⟨k, hk⟩ := cov (Q ∘ Y)
  exact Glue.congruent_iso Q (h k p cr (Q ∘ Y) (Glue.minimizes_iso hY Q) G (lq.trans hm) hn' hk)

/-! ### Half planes -/

/-- The points `C` and `C'` are opposite with respect to `c`. -/
noncomputable def oppK (c q C C' Q Q' : Nat) : Bool :=
  and (al (fun r => decide (Int.add (lz C r) (lz C' r) = Int.mul 2 (lz c r))) 75) (Nat.ble (Nat.add Q Q') (Nat.add (Nat.mul 2 q) (Nat.add (cpW c C) (cpW c C'))))

theorem cpW_eq (c C : ℕ) : ((cpW c C : ℕ) : ℝ) = ∑ r ∈ range 75, ((kz C r : ℝ) - kz c r) ^ 2 := by
  unfold cpW
  rw [ssq_eq]
  refine sum_congr rfl fun r _ => ?_
  have : (Int.sub (lz C r) (lz c r) : ℤ) = kz C r - kz c r := rfl
  rw [this]; push_cast; ring

/-- **Two opposite half planes** cover everything. -/
theorem opp {c q C C' Q Q' : ℕ} (h : oppK c q C C' Q Q' = true) (Y : Config) : Pwr c q C Q Y ∨ Pwr c q C' Q' Y := by
  have b := bt h
  have e : ∀ r ∈ range 75, (kz C' r : ℝ) = 2 * kz c r - kz C r := fun r hr => by
    have k := of_decide_eq_true (al_sound b.1 (mem_range.mp hr))
    have k : kz C r + kz C' r = 2 * kz c r := k
    have : ((kz C r + kz C' r : ℤ) : ℝ) = ((2 * kz c r : ℤ) : ℝ) := by rw [k]
    push_cast at this; linarith
  have l : ((Q + Q' : ℕ) : ℝ) ≤ ((2 * q + (cpW c C + cpW c C') : ℕ) : ℝ) := Nat.cast_le.mpr (nb b.2)
  push_cast at l
  rw [cpW_eq, cpW_eq] at l
  by_contra hh
  rw [not_or] at hh
  unfold Pwr at hh
  have u := add_lt_add (not_le.mp hh.1) (not_le.mp hh.2)
  have s : (∑ r ∈ range 75, (yc Y r - kz C r / 2 ^ 20) ^ 2) + ∑ r ∈ range 75, (yc Y r - kz C' r / 2 ^ 20) ^ 2 =
      2 * (∑ r ∈ range 75, (yc Y r - kz c r / 2 ^ 20) ^ 2) + ((∑ r ∈ range 75, ((kz C r : ℝ) - kz c r) ^ 2) + ∑ r ∈ range 75, ((kz C' r : ℝ) - kz c r) ^ 2) / 2 ^ 40 := by
    rw [add_div, sum_div, sum_div, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun r hr => by rw [e r hr]; ring
  have v := div_le_div_of_nonneg_right l (by positivity : (0 : ℝ) ≤ 2 ^ 40)
  have w : ((Q : ℝ) + Q') / 2 ^ 40 = Q / 2 ^ 40 + Q' / 2 ^ 40 := add_div _ _ _
  have w' : (2 * (q : ℝ) + ((∑ r ∈ range 75, ((kz C r : ℝ) - kz c r) ^ 2) + ∑ r ∈ range 75, ((kz C' r : ℝ) - kz c r) ^ 2)) / 2 ^ 40 =
    2 * (q / 2 ^ 40) + ((∑ r ∈ range 75, ((kz C r : ℝ) - kz c r) ^ 2) + ∑ r ∈ range 75, ((kz C' r : ℝ) - kz c r) ^ 2) / 2 ^ 40 := by ring
  rw [w, w'] at v
  linarith

/-- Three points whose mean is `c`. -/
noncomputable def oppK3 (c q C C' C'' Q Q' Q'' : Nat) : Bool :=
  and (al (fun r => decide (Int.add (Int.add (lz C r) (lz C' r)) (lz C'' r) = Int.mul 3 (lz c r))) 75)
    (Nat.ble (Nat.add (Nat.add Q Q') Q'') (Nat.add (Nat.mul 3 q) (Nat.add (Nat.add (cpW c C) (cpW c C')) (cpW c C''))))

/-- **Three half planes** with normals that sum to zero cover everything. -/
theorem opp3 {c q C C' C'' Q Q' Q'' : ℕ} (h : oppK3 c q C C' C'' Q Q' Q'' = true) (Y : Config) : Pwr c q C Q Y ∨ Pwr c q C' Q' Y ∨ Pwr c q C'' Q'' Y := by
  have b := bt h
  have e : ∀ r ∈ range 75, (kz C'' r : ℝ) = 3 * kz c r - kz C r - kz C' r := fun r hr => by
    have k := of_decide_eq_true (al_sound b.1 (mem_range.mp hr))
    have k : kz C r + kz C' r + kz C'' r = 3 * kz c r := k
    have : ((kz C r + kz C' r + kz C'' r : ℤ) : ℝ) = ((3 * kz c r : ℤ) : ℝ) := by rw [k]
    push_cast at this; linarith
  have l : ((Q + Q' + Q'' : ℕ) : ℝ) ≤ ((3 * q + (cpW c C + cpW c C' + cpW c C'') : ℕ) : ℝ) := Nat.cast_le.mpr (nb b.2)
  push_cast at l
  rw [cpW_eq, cpW_eq, cpW_eq] at l
  by_contra hh
  rw [not_or, not_or] at hh
  unfold Pwr at hh
  have u := add_lt_add (add_lt_add (not_le.mp hh.1) (not_le.mp hh.2.1)) (not_le.mp hh.2.2)
  have s : (∑ r ∈ range 75, (yc Y r - kz C r / 2 ^ 20) ^ 2) + (∑ r ∈ range 75, (yc Y r - kz C' r / 2 ^ 20) ^ 2) + ∑ r ∈ range 75, (yc Y r - kz C'' r / 2 ^ 20) ^ 2 =
      3 * (∑ r ∈ range 75, (yc Y r - kz c r / 2 ^ 20) ^ 2) +
        ((∑ r ∈ range 75, ((kz C r : ℝ) - kz c r) ^ 2) + (∑ r ∈ range 75, ((kz C' r : ℝ) - kz c r) ^ 2) + ∑ r ∈ range 75, ((kz C'' r : ℝ) - kz c r) ^ 2) / 2 ^ 40 := by
    rw [add_div, add_div, sum_div, sum_div, sum_div, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun r hr => by rw [e r hr]; ring
  have v := div_le_div_of_nonneg_right l (by positivity : (0 : ℝ) ≤ 2 ^ 40)
  have w : ((Q : ℝ) + Q' + Q'') / 2 ^ 40 = Q / 2 ^ 40 + Q' / 2 ^ 40 + Q'' / 2 ^ 40 := by ring
  have w' : (3 * (q : ℝ) + ((∑ r ∈ range 75, ((kz C r : ℝ) - kz c r) ^ 2) + (∑ r ∈ range 75, ((kz C' r : ℝ) - kz c r) ^ 2) + ∑ r ∈ range 75, ((kz C'' r : ℝ) - kz c r) ^ 2)) / 2 ^ 40 =
    3 * (q / 2 ^ 40) + ((∑ r ∈ range 75, ((kz C r : ℝ) - kz c r) ^ 2) + (∑ r ∈ range 75, ((kz C' r : ℝ) - kz c r) ^ 2) + ∑ r ∈ range 75, ((kz C'' r : ℝ) - kz c r) ^ 2) / 2 ^ 40 := by ring
  rw [w, w'] at v
  linarith

/-- The parts for another comparison with the same centre. -/
theorem StepW.change {D : Dat} {hu : ∀ i : Fin 25, unitOk D i = true} (hD : D.x = (T.D t).x) {w : Config → Prop} {ρ : ℝ} : StepW (T.change t D hu) t w ρ ↔ StepW T t w ρ := by
  unfold StepW; rw [change_X hD]; exact Iff.rfl

/-- **The wedges around the table**: `P k` is the half plane with the direction `k` of `2 m` directions, `P (k + m)` is the opposite one. -/
theorem around {m : ℕ} (P : ℕ → Prop) (per : ∀ k, P (k + 2 * m) ↔ P k) (o : ∀ k, P k ∨ P (k + m)) : ∃ k, P (k + m) ∧ P (k + 1) := by
  by_contra h
  have h : ∀ k, P (k + m) → ¬ P (k + 1) := fun k a b => h ⟨k, a, b⟩
  have st : ∀ k, P (k + m) → P (k + 1 + m) := fun k a => (o (k + 1)).resolve_left (h k a)
  have it : ∀ j k, P (k + m) → P (k + j + m) := fun j => by
    induction j with
    | zero => exact fun k a => a
    | succ j ih => exact fun k a => st _ (ih k a)
  have : ∃ k, P (k + m) := by
    rcases o 0 with a | a
    · refine ⟨m, ?_⟩
      have := (per 0).mpr a
      rwa [two_mul, zero_add] at this
    · exact ⟨0, a⟩
  obtain ⟨k, a⟩ := this
  have b := it (m + 1) k a
  have e : k + (m + 1) + m = k + 1 + 2 * m := by ring
  rw [e, per] at b
  exact h k a b

set_option maxHeartbeats 1600000 in
/-- The part of a shell where `w` holds, for a configuration in the frame of the table; the constant of the comparison is `-ln / 2 ^ 20`. -/
theorem shell_coreW (sep : Sep) {E : Xs} {Pm : PSD.Params} {cols g m K ln : ℕ} {R2 : ℝ} {s : Sh} {l : Lin} {P : List Pa} {Ps : List Pq} {x : Sx} {w : Config → Prop}
    (H : TabS (T.D t) E Pm cols g m K R2 (fun _ => 5700) (fun _ => 20000)) (h : shellNS (T.D t) E K g ln s l P Ps x = true) (hR : (l.b : ℝ) / 2 ^ 20 ≤ R2)
    (hI : ∀ p ∈ l.I, CopyW T t w s.c s.q p.C p.Q) (hW : ∀ p ∈ l.W, (∀ k ∈ p.L, CopyW T t w s.c s.q k.C k.Q) ∧ ∀ k ∈ p.L', CopyW T t w s.c s.q k.C k.Q)
    (hP : ∀ p ∈ P, (∀ k ∈ p.L, CopyW T t w s.c s.q k.C k.Q) ∧ ∀ k ∈ p.L', CopyW T t w s.c s.q k.C k.Q)
    (hQ0 : ∀ p ∈ Ps, (∀ k ∈ p.L, CopyW T t w s.c s.q k.C k.Q) ∧ ∀ k ∈ p.L', CopyW T t w s.c s.q k.C k.Q)
    (inner : l.a = 0 ∨ StepA T t ((l.a : ℝ) / 2 ^ 20)) : StepW T t w ((l.b : ℝ) / 2 ^ 20) := by
  intro p cr Y hY G hm hn hw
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
  have nr := H.compare hY.1.2 (stationary_of_minimizes hY) G (hm.trans hR) fun i j hij => ⟨by
      have := sep Y hY i j hij.ne; norm_num at this ⊢; exact this.le, by
      have := norm_sub_le (Y i) (Y j)
      rw [hY.1.2, hY.1.2] at this; unfold chord; norm_num at this ⊢; exact this⟩
  by_contra cg
  have far : (l.a : ℝ) / 2 ^ 20 ≤ mass (Y - tabC (T.D t)) := by
    rcases inner with z | inner
    · rw [z, Nat.cast_zero, zero_div]; exact sum_nonneg fun _ _ => by positivity
    · by_contra far
      exact cg (inner p cr Y hY (not_le.mp far).le hn)
  have eU := hY.energy_lt_U
  have dn1 : ((s.dn : ℕ) : ℝ) ≤ (262139 : ℕ) := Nat.cast_le.mpr (nb b6.2)
  have cen := (cen_sum hu b6.1).trans (pow_le_pow_left₀ (by positivity) (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast at dn1; norm_num; linarith : ((s.dn : ℝ) + 5) / 2 ^ 34 ≤ 1 / 2 ^ 16) 2)
  have hh : mass (Y - T.X t) ≤ 1 / 2 := hm.trans (hR.trans H.r2)
  have ex := linXS_sound b10.1 H.norm hY.1.2 cen (fun p hp => hI p hp Y hY.1.2 hh hn hw)
    (fun p hp => ⟨fun k hk => (hW p hp).1 k hk Y hY.1.2 hh hn hw, fun k hk => (hW p hp).2 k hk Y hY.1.2 hh hn hw⟩)
    (fun p hp => ⟨fun k hk => (hP p hp).1 k hk Y hY.1.2 hh hn hw, fun k hk => (hP p hp).2 k hk Y hY.1.2 hh hn hw⟩)
    (fun p hp => ⟨fun k hk => (hQ0 p hp).1 k hk Y hY.1.2 hh hn hw, fun k hk => (hQ0 p hp).2 k hk Y hY.1.2 hh hn hw⟩) far hm
  -- the radius
  have hRR : mass (Y - tabC (T.D t)) ≤ ((l.R : ℝ) / 2 ^ 20) ^ 2 := by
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
  have f5 : ∑ r ∈ range 75, yc (Y - tabC (T.D t)) r ^ 2 ≤ ((l.R : ℝ) / 2 ^ 20) ^ 2 := by rw [sum_sq_yc]; exact hRR
  have f4 := (abs_le.mp (cs (by positivity) (by positivity) f3 f5)).1
  rw [sum_inner_yc] at f4
  -- the numbers
  have la0 : TabOk.lam (T.D t) = -((ln : ℝ) / 2 ^ 20) := by
    unfold TabOk.lam; rw [of_decide_eq_true b8.1]
    change (((1100 - (ln : ℤ) : ℤ) : ℝ) - 1100) / 2 ^ 20 = _
    push_cast; ring
  have pe0 : TabOk.pen (T.D t) = 0 := by unfold TabOk.pen; rw [of_decide_eq_true b8.2]; simp
  rw [la0, pe0, zero_mul, add_zero, conS_eq] at nr
  have cC : ((conS (T.D t) K : ℕ) : ℝ) ≤ (s.C : ℕ) := Nat.cast_le.mpr (nb b9.1)
  have fin := Nat.blt_eq.mp b10.2
  have fin : (((wiH l.W + (paH P + x.H) + ln * l.b) * 36028797018963968000000000 + s.C * 2305843009213693952000000000 + ((100 + g) * (s.F + 5 * s.e) * l.R * 10000000 +
      (100 + 2 * g) * 96584184980498881362665049953931362304) : ℕ) : ℝ) <
      ((l.T * l.a * l.b * 34359738368000000000 + (100 + 2 * g) * s.E * 180143985094819840000000 : ℕ) : ℝ) := Nat.cast_lt.mpr fin
  push_cast at fin
  have g1 : (0 : ℝ) ≤ 1 + 2 * ((g : ℝ) / 100) := by positivity
  have u1 : energy Y - energy (tabC (T.D t)) ≤ 2438127603 / 10 ^ 7 - (s.E : ℝ) / 2 ^ 41 := by unfold U at eU; norm_num at eU ⊢; linarith
  have v1 := mul_le_mul_of_nonneg_left u1 g1
  have v2 := mul_le_mul_of_nonneg_left f4 (by positivity : (0 : ℝ) ≤ 1 + (g : ℝ) / 100)
  have v3 := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ (ln : ℝ) / 2 ^ 20)
  have v4 := div_le_div_of_nonneg_right cC (by positivity : (0 : ℝ) ≤ 2 ^ 34)
  rw [← sub_pos] at fin
  have fin := div_pos fin (by positivity : (0 : ℝ) < 2 ^ 95 * 10 ^ 9)
  have id : ((l.T : ℝ) * l.a * l.b * 34359738368000000000 + (100 + 2 * g) * s.E * 180143985094819840000000 -
      ((((wiH l.W : ℕ) : ℝ) + (((paH P : ℕ) : ℝ) + x.H) + (ln : ℝ) * l.b) * 36028797018963968000000000 + s.C * 2305843009213693952000000000 + ((100 + g) * (s.F + 5 * s.e) * l.R * 10000000 +
      (100 + 2 * g) * 96584184980498881362665049953931362304))) / (2 ^ 95 * 10 ^ 9) =
      (-((ln : ℝ) / 2 ^ 20)) * ((l.b : ℝ) / 2 ^ 20) + (l.T : ℝ) * l.a * l.b / 2 ^ 60 - ((wiH l.W : ℕ) : ℝ) / 2 ^ 40 - ((paH P : ℕ) : ℝ) / 2 ^ 40 - (x.H : ℝ) / 2 ^ 40 - (s.C : ℝ) / 2 ^ 34 -
        (1 + (g : ℝ) / 100) * (((s.F : ℝ) / 2 ^ 75 + 5 * ((s.e : ℝ) / 2 ^ 75)) * ((l.R : ℝ) / 2 ^ 20)) -
        (1 + 2 * ((g : ℝ) / 100)) * (2438127603 / 10 ^ 7 - (s.E : ℝ) / 2 ^ 41) := by ring
  rw [id] at fin
  linarith
end T25.Start
#print axioms T25.Start.shell_coreW
#print axioms T25.Start.StepA.of_parts
#print axioms T25.Start.opp
#print axioms T25.Start.around
