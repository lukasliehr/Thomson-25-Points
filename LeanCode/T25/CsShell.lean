import T25.CpShell
import T25.CsShellK
import T25.CsLin
import T25.CsKind
import T25.ShellTwo

/-! # Shells and whole balls with pairs and products of copies
The comparison has the constant `-ln / 2 ^ 20`; the difference of the energies of the table and of the critical configuration pays `ln / 2 ^ 20` times the square of the
outer radius. -/

namespace T25.Start
open Finset CAP T25.Pd T25.Ref T25.Ref.Cert T25.Ref.Cell
variable {n : ℕ} {T : Tabs n} {t : Fin n}

set_option maxHeartbeats 1600000 in
/-- A shell, or a whole ball if the inner radius is zero; the constant of the comparison is `-ln / 2 ^ 20`. -/
theorem shell_coreS (sep : Sep) {E : Xs} {Pm : PSD.Params} {cols g m K ln : ℕ} {R2 : ℝ} {s : Sh} {l : Lin} {P : List Pa} {Ps : List Pq} {x : Sx}
    (H : TabS (T.D t) E Pm cols g m K R2 (fun _ => 5700) (fun _ => 20000)) (h : shellNS (T.D t) E K g ln s l P Ps x = true) (hR : (l.b : ℝ) / 2 ^ 20 ≤ R2)
    (hI : ∀ p ∈ l.I, CopyC T t s.c s.q p.C p.Q) (hW : ∀ p ∈ l.W, (∀ k ∈ p.L, CopyC T t s.c s.q k.C k.Q) ∧ ∀ k ∈ p.L', CopyC T t s.c s.q k.C k.Q)
    (hP : ∀ p ∈ P, (∀ k ∈ p.L, CopyC T t s.c s.q k.C k.Q) ∧ ∀ k ∈ p.L', CopyC T t s.c s.q k.C k.Q)
    (hQ0 : ∀ p ∈ Ps, (∀ k ∈ p.L, CopyC T t s.c s.q k.C k.Q) ∧ ∀ k ∈ p.L', CopyC T t s.c s.q k.C k.Q)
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
  have ex := linXS_sound b10.1 H.norm hQ.1.2 cen (fun p hp => hI p hp (Q ∘ Y) hQ.1.2 hh hn')
    (fun p hp => ⟨fun k hk => (hW p hp).1 k hk (Q ∘ Y) hQ.1.2 hh hn', fun k hk => (hW p hp).2 k hk (Q ∘ Y) hQ.1.2 hh hn'⟩)
    (fun p hp => ⟨fun k hk => (hP p hp).1 k hk (Q ∘ Y) hQ.1.2 hh hn', fun k hk => (hP p hp).2 k hk (Q ∘ Y) hQ.1.2 hh hn'⟩)
    (fun p hp => ⟨fun k hk => (hQ0 p hp).1 k hk (Q ∘ Y) hQ.1.2 hh hn', fun k hk => (hQ0 p hp).2 k hk (Q ∘ Y) hQ.1.2 hh hn'⟩) far hm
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

/-- **A shell** with pairs of copies. -/
theorem shell_stepS (sep : Sep) {E : Xs} {Pm : PSD.Params} {cols g m K ln : ℕ} {R2 : ℝ} {s : Sh} {l : Lin} {P : List Pa} {Ps : List Pq} {x : Sx}
    (H : TabS (T.D t) E Pm cols g m K R2 (fun _ => 5700) (fun _ => 20000)) (h : shellNS (T.D t) E K g ln s l P Ps x = true) (hR : (l.b : ℝ) / 2 ^ 20 ≤ R2)
    (hI : ∀ p ∈ l.I, CopyC T t s.c s.q p.C p.Q) (hW : ∀ p ∈ l.W, (∀ k ∈ p.L, CopyC T t s.c s.q k.C k.Q) ∧ ∀ k ∈ p.L', CopyC T t s.c s.q k.C k.Q)
    (hP : ∀ p ∈ P, (∀ k ∈ p.L, CopyC T t s.c s.q k.C k.Q) ∧ ∀ k ∈ p.L', CopyC T t s.c s.q k.C k.Q)
    (hQ0 : ∀ p ∈ Ps, (∀ k ∈ p.L, CopyC T t s.c s.q k.C k.Q) ∧ ∀ k ∈ p.L', CopyC T t s.c s.q k.C k.Q)
    (inner : StepA T t ((l.a : ℝ) / 2 ^ 20)) : StepA T t ((l.b : ℝ) / 2 ^ 20) := shell_coreS sep H h hR hI hW hP hQ0 (Or.inr inner)

/-- **A whole ball by one comparison** with pairs of copies. -/
theorem ball_stepS (sep : Sep) {E : Xs} {Pm : PSD.Params} {cols g m K ln : ℕ} {R2 : ℝ} {s : Sh} {l : Lin} {P : List Pa} {Ps : List Pq} {x : Sx}
    (H : TabS (T.D t) E Pm cols g m K R2 (fun _ => 5700) (fun _ => 20000)) (h : shellNS (T.D t) E K g ln s l P Ps x = true) (hR : (l.b : ℝ) / 2 ^ 20 ≤ R2)
    (hI : ∀ p ∈ l.I, CopyC T t s.c s.q p.C p.Q) (hW : ∀ p ∈ l.W, (∀ k ∈ p.L, CopyC T t s.c s.q k.C k.Q) ∧ ∀ k ∈ p.L', CopyC T t s.c s.q k.C k.Q)
    (hP : ∀ p ∈ P, (∀ k ∈ p.L, CopyC T t s.c s.q k.C k.Q) ∧ ∀ k ∈ p.L', CopyC T t s.c s.q k.C k.Q)
    (hQ0 : ∀ p ∈ Ps, (∀ k ∈ p.L, CopyC T t s.c s.q k.C k.Q) ∧ ∀ k ∈ p.L', CopyC T t s.c s.q k.C k.Q)
    (h0 : l.a = 0) : StepA T t ((l.b : ℝ) / 2 ^ 20) := shell_coreS sep H h hR hI hW hP hQ0 (Or.inl h0)
end T25.Start
#print axioms T25.Start.shell_stepS
#print axioms T25.Start.ball_stepS
