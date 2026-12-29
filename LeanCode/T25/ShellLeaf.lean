import T25.ShellTwo
import T25.ShellLeafK

/-! # A shell with leaves
A comparison on a shell `a ≤ |Y - X|² ≤ b` with a penalty of the soft directions: every minimizer in the shell whose nearest table is this one satisfies the inequality
of the start region (`In`), so the leaves of a ball (`AccM`) also prove a shell. -/

namespace T25.Start
open Finset CAP T25.Pd T25.Ref T25.Ref.Cert
open scoped RealInnerProductSpace
variable {n : ℕ} {T : Tabs n} {t : Fin n}

/-- The aligned start of a table, from the inequality of the comparison for this configuration (the proof of `start'`). -/
theorem startA (sep : Sep) {D : Dat} {S : SD} (hu : ∀ i : Fin 25, unitOk D i = true) (hx : D.x = S.x)
    (hl : D.la = S.lam + 1100) (hp : D.W.kap = S.pen) (h : startK S D.v = true) {Y : Config} (hY : minimizes Y)
    (hm : mass (Y - tabC D) ≤ ((S.rn : ℝ) / 100000) ^ 2)
    (nh : ∃ Q : V ≃ₗᵢ[ℝ] V, Gauge (tabC D) (Q ∘ Y - tabC D) ∧ mass (Q ∘ Y - tabC D) ≤ mass (Y - tabC D) ∧
      TabOk.lam D * mass (Q ∘ Y - tabC D) ≤ (1 + 2 * (S.g / 100 : ℝ)) * (energy Y - energy (tabC D)) +
        TabOk.pen D * soft (softV D) (Q ∘ Y - tabC D) - (1 + (S.g / 100 : ℝ)) * ∑ i, ⟪force (tabC D) i, (Q ∘ Y - tabC D) i⟫) :
    ∃ Q : V ≃ₗᵢ[ℝ] V, mass (Q ∘ Y - tabC D) ≤ mass (Y - tabC D) ∧ In S (Q ∘ Y) := by
  have a1 := bt h
  have a2 := bt a1.1
  have a3 := bt a2.1
  have a4 := bt a2.2
  have a5 := bt a4.2
  have a6 := bt a1.2
  have a7 := bt a6.1
  have a8 := bt a6.2
  have a9 := bt a8.2
  have a10 := bt a9.1
  have pr : ∀ i j : Fin 25, pairOk D.x S.m i j = true := fun i j => by rw [hx]; exact al_sound (al_sound a3.1 i.isLt) j.isLt
  have he : ∀ i : Fin 25, er S.m i ≤ S.e := fun i => nb (al_sound a3.2 i.isLt)
  have hE : (S.E : ℝ) / 2 ^ 41 ≤ energy (tabC D) :=
    (div_le_div_of_nonneg_right (by exact_mod_cast nb a4.1) (by positivity)).trans (en_le hu pr)
  obtain ⟨Q, G, l, nr⟩ := nh
  have hQ := Glue.minimizes_iso hY Q
  have eU := hY.energy_lt_U
  refine ⟨Q, l, ?_⟩
  generalize Q ∘ Y = y at *
  have hm := l.trans hm
  have y1 := hQ.1.2
  obtain ⟨b0, n0, t0⟩ := soft_sound hu hx hm (bt a7.1).1
  obtain ⟨b1, n1, t1⟩ := soft_sound hu hx hm (bt (bt a7.1).2).1
  obtain ⟨b2, n2, t2⟩ := soft_sound hu hx hm (bt (bt a7.1).2).2
  have g0 := gau_sound hu hx y1 G (by norm_num) (bt a8.1).1
  have g1 := gau_sound hu hx y1 G (by norm_num) (bt (bt a8.1).2).1
  have g2 := gau_sound hu hx y1 G (by norm_num) (bt (bt a8.1).2).2
  obtain ⟨c1, c2⟩ := sca_sound a9.2
  -- the rounding of the centre
  have rs := raw_sum hu
  rw [hx] at rs
  have d1 : ((ssq (dl S.x S.c) 75 : ℕ) : ℝ) ≤ (S.dn : ℝ) ^ 2 := by rw [sq]; exact_mod_cast nb a5.2
  rw [ssq_eq] at d1
  have d1 : ∑ r ∈ range 75, ((xr S.x r : ℝ) / 2 ^ 34 - (Cell.kz S.c r : ℝ) / 2 ^ 20) ^ 2 ≤ ((S.dn : ℝ) / 2 ^ 34) ^ 2 := by
    have e : ∑ r ∈ range 75, ((xr S.x r : ℝ) / 2 ^ 34 - (Cell.kz S.c r : ℝ) / 2 ^ 20) ^ 2 = (∑ r ∈ range 75, (dl S.x S.c r : ℝ) ^ 2) / 2 ^ 68 := by
      rw [sum_div]
      refine sum_congr rfl fun r _ => ?_
      have : (dl S.x S.c r : ℝ) = xr S.x r - 16384 * Cell.kz S.c r := by
        change ((xr S.x r - 16384 * Cell.kz S.c r : ℤ) : ℝ) = _; push_cast; ring
      rw [this]; ring
    rw [e, div_pow]
    exact (div_le_div_of_nonneg_right d1 (by positivity)).trans (le_of_eq (by ring))
  have hδ : ∑ r ∈ range 75, (Cell.yc (tabC D) r - (Cell.kz S.c r : ℝ) / 2 ^ 20) ^ 2 ≤ (((S.dn : ℝ) + 5) / 2 ^ 34) ^ 2 := by
    have := tri (by positivity) (by positivity) rs d1
    have e : ∑ r ∈ range 75, (Cell.yc (tabC D) r - (xr S.x r : ℝ) / 2 ^ 34 + ((xr S.x r : ℝ) / 2 ^ 34 - (Cell.kz S.c r : ℝ) / 2 ^ 20)) ^ 2 =
        ∑ r ∈ range 75, (Cell.yc (tabC D) r - (Cell.kz S.c r : ℝ) / 2 ^ 20) ^ 2 := sum_congr rfl fun r _ => by ring
    rw [e] at this
    exact this.trans (le_of_eq (by ring))
  -- the force
  have f1 : ((ssq (fun r => Int.sub (Int.mul (Int.ofNat (Nat.add 100 S.g)) (hr S.x S.m (Nat.div r 3) (Nat.mod r 3))) (Int.mul 3602879701896396800 (lz S.f r))) 75 : ℕ) : ℝ) ≤ (S.phi : ℝ) ^ 2 := by
    rw [sq]; exact_mod_cast nb a5.1
  rw [ssq_eq] at f1
  have f1 : ∑ r ∈ range 75, ((1 + (S.g : ℝ) / 100) * ((hr S.x S.m (r / 3) (r % 3) : ℝ) / 2 ^ 75) - (Cell.kz S.f r : ℝ) / 2 ^ 20) ^ 2 ≤ ((S.phi : ℝ) / (100 * 2 ^ 75)) ^ 2 := by
    have e : ∑ r ∈ range 75, ((1 + (S.g : ℝ) / 100) * ((hr S.x S.m (r / 3) (r % 3) : ℝ) / 2 ^ 75) - (Cell.kz S.f r : ℝ) / 2 ^ 20) ^ 2 =
        (∑ r ∈ range 75, ((Int.sub (Int.mul (Int.ofNat (Nat.add 100 S.g)) (hr S.x S.m (Nat.div r 3) (Nat.mod r 3))) (Int.mul 3602879701896396800 (lz S.f r)) : ℤ) : ℝ) ^ 2) / (100 * 2 ^ 75) ^ 2 := by
      rw [sum_div]
      refine sum_congr rfl fun r _ => ?_
      change _ = ((((100 + S.g : ℕ) : ℤ) * hr S.x S.m (r / 3) (r % 3) - 3602879701896396800 * Cell.kz S.f r : ℤ) : ℝ) ^ 2 / _
      rw [← div_pow]; congr 1; push_cast; ring
    rw [e, div_pow]
    exact div_le_div_of_nonneg_right f1 (by positivity)
  have f2 := force_sum hu pr he
  rw [hx] at f2
  have f2 : ∑ r ∈ range 75, ((1 + (S.g : ℝ) / 100) * Cell.yc (force (tabC D)) r - (1 + (S.g : ℝ) / 100) * ((hr S.x S.m (r / 3) (r % 3) : ℝ) / 2 ^ 75)) ^ 2 ≤ ((1 + (S.g : ℝ) / 100) * (5 * ((S.e : ℝ) / 2 ^ 75))) ^ 2 := by
    have e : ∑ r ∈ range 75, ((1 + (S.g : ℝ) / 100) * Cell.yc (force (tabC D)) r - (1 + (S.g : ℝ) / 100) * ((hr S.x S.m (r / 3) (r % 3) : ℝ) / 2 ^ 75)) ^ 2 =
        (1 + (S.g : ℝ) / 100) ^ 2 * ∑ r ∈ range 75, (Cell.yc (force (tabC D)) r - (hr S.x S.m (r / 3) (r % 3) : ℝ) / 2 ^ 75) ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun r _ => by ring
    rw [e, mul_pow]
    exact mul_le_mul_of_nonneg_left f2 (by positivity)
  have f3 : ∑ r ∈ range 75, ((1 + (S.g : ℝ) / 100) * Cell.yc (force (tabC D)) r - (Cell.kz S.f r : ℝ) / 2 ^ 20) ^ 2 ≤
      ((S.phi : ℝ) / (100 * 2 ^ 75) + (1 + (S.g : ℝ) / 100) * (5 * ((S.e : ℝ) / 2 ^ 75))) ^ 2 := by
    have := tri (by positivity) (by positivity) f1 f2
    refine le_trans (le_of_eq (sum_congr rfl fun r _ => ?_)) this
    ring
  have f4 : ∑ r ∈ range 75, (Cell.kz S.f r : ℝ) / 2 ^ 20 * (Cell.yc (tabC D) r - (Cell.kz S.c r : ℝ) / 2 ^ 20) ≤ ((S.gam : ℝ) + 5 * S.G) / 2 ^ 54 := by
    have u := of_decide_eq_true a10.1
    have u : ((smZ (fun r => Int.mul (lz S.f r) (dl S.x S.c r)) 75 : ℤ) : ℝ) ≤ S.gam := by exact_mod_cast u
    rw [smZ_eq, Int.cast_sum] at u
    have w : ((ssq (lz S.f) 75 : ℕ) : ℝ) ≤ (S.G : ℝ) ^ 2 := by rw [sq]; exact_mod_cast nb a10.2
    rw [ssq_eq] at w
    have w : ∑ r ∈ range 75, (Cell.kz S.f r : ℝ) ^ 2 ≤ (S.G : ℝ) ^ 2 := w
    have c := (abs_le.mp (cs (Nat.cast_nonneg S.G) (by positivity) w rs)).2
    have e : ∑ r ∈ range 75, (Cell.kz S.f r : ℝ) / 2 ^ 20 * (Cell.yc (tabC D) r - (Cell.kz S.c r : ℝ) / 2 ^ 20) =
        1 / 2 ^ 54 * ∑ r ∈ range 75, ((Int.mul (lz S.f r) (dl S.x S.c r) : ℤ) : ℝ) +
        1 / 2 ^ 20 * ∑ r ∈ range 75, (Cell.kz S.f r : ℝ) * (Cell.yc (tabC D) r - (xr S.x r : ℝ) / 2 ^ 34) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun r _ => ?_
      have : ((Int.mul (lz S.f r) (dl S.x S.c r) : ℤ) : ℝ) = Cell.kz S.f r * (xr S.x r - 16384 * Cell.kz S.c r) := by
        change ((Cell.kz S.f r * (xr S.x r - 16384 * Cell.kz S.c r) : ℤ) : ℝ) = _; push_cast; ring
      rw [this]; ring
    rw [e]
    generalize ∑ r ∈ range 75, ((Int.mul (lz S.f r) (dl S.x S.c r) : ℤ) : ℝ) = A at *
    generalize ∑ r ∈ range 75, (Cell.kz S.f r : ℝ) * (Cell.yc (tabC D) r - (xr S.x r : ℝ) / 2 ^ 34) = B at *
    norm_num at c ⊢; linarith
  -- the comparison in coordinates
  have s0 := row_sound (D := D) (by norm_num) (bt a7.2).1 (y - tabC D)
  have s1 := row_sound (D := D) (by norm_num) (bt (bt a7.2).2).1 (y - tabC D)
  have s2 := row_sound (D := D) (by norm_num) (bt (bt a7.2).2).2 (y - tabC D)
  have el : TabOk.lam D = (S.lam : ℝ) / 2 ^ 20 := by unfold TabOk.lam; rw [hl]; push_cast; ring
  have ep : TabOk.pen D = (S.pen : ℝ) / 2 ^ 20 := by unfold TabOk.pen; rw [hp]; push_cast; ring
  rw [el, ep, soft, Fin.sum_univ_three] at nr
  have s0 : ∑ i, ⟪softV D 0 i, (y - tabC D) i⟫ = _ := s0
  have s1 : ∑ i, ⟪softV D 1 i, (y - tabC D) i⟫ = _ := s1
  have s2 : ∑ i, ⟪softV D 2 i, (y - tabC D) i⟫ = _ := s2
  rw [s0, s1, s2, ← sum_inner_yc, ← sum_sq_yc] at nr
  rw [← sum_sq_yc] at hm
  have key := flat_tab (d := Cell.yc (y - tabC D)) (δ := fun r => Cell.yc (tabC D) r - (Cell.kz S.c r : ℝ) / 2 ^ 20)
    (F := fun r => (1 + (S.g : ℝ) / 100) * Cell.yc (force (tabC D)) r) (E := (1 + 2 * ((S.g : ℝ) / 100)) * (2438127603 / 10 ^ 7 - (S.E : ℝ) / 2 ^ 41))
    (by positivity : (0 : ℝ) ≤ (S.lam : ℝ) / 2 ^ 20) (by positivity : (0 : ℝ) ≤ (S.pen : ℝ) / 2 ^ 20) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hm hδ n0 n1 n2 t0 t1 t2 f3 f4 (by
      have e : ∑ r ∈ range 75, (1 + (S.g : ℝ) / 100) * Cell.yc (force (tabC D)) r * Cell.yc (y - tabC D) r =
          (1 + (S.g : ℝ) / 100) * ∑ r ∈ range 75, Cell.yc (force (tabC D)) r * Cell.yc (y - tabC D) r := by
        rw [mul_sum]; exact sum_congr rfl fun r _ => by ring
      rw [e]
      refine nr.trans ?_
      have u : energy Y - energy (tabC D) ≤ 2438127603 / 10 ^ 7 - (S.E : ℝ) / 2 ^ 41 := by unfold U at eU; norm_num at eU ⊢; linarith
      have v := mul_le_mul_of_nonneg_left u (by positivity : (0 : ℝ) ≤ (1 + 2 * ((S.g : ℝ) / 100)))
      linarith) c1
  have ev : ∀ r, Cell.yc (y - tabC D) r + (Cell.yc (tabC D) r - (Cell.kz S.c r : ℝ) / 2 ^ 20) = Cell.yc y r - (Cell.kz S.c r : ℝ) / 2 ^ 20 := fun r => by rw [yc_sub]; ring
  simp only [ev] at key
  refine ⟨hQ, stat_of sep hQ, ?_, ?_, ?_⟩
  · unfold Cell.TabIn
    refine key.trans (le_of_eq ?_)
    congr 1
    have p : ∀ s : ℕ, ∑ r ∈ range 75, (Cell.kz s r : ℝ) / 2 ^ 20 * (Cell.yc y r - (Cell.kz S.c r : ℝ) / 2 ^ 20) =
        1 / 2 ^ 20 * ∑ r ∈ range 75, (Cell.kz s r : ℝ) * (Cell.yc y r - (Cell.kz S.c r : ℝ) / 2 ^ 20) := fun s => by
      rw [mul_sum]; exact sum_congr rfl fun r _ => by ring
    rw [p, p, p]
    change _ = (S.pen : ℝ) / 2 ^ 60 * ((∑ r ∈ range 75, (Cell.kz S.r0.s r : ℝ) * (Cell.yc y r - (Cell.kz S.c r : ℝ) / 2 ^ 20)) ^ 2 +
      ((∑ r ∈ range 75, (Cell.kz S.r1.s r : ℝ) * (Cell.yc y r - (Cell.kz S.c r : ℝ) / 2 ^ 20)) ^ 2 +
      ((∑ r ∈ range 75, (Cell.kz S.r2.s r : ℝ) * (Cell.yc y r - (Cell.kz S.c r : ℝ) / 2 ^ 20)) ^ 2 + 0)))
    ring
  · unfold Cell.InB
    have := tri (by positivity) (by positivity) hm hδ
    simp only [ev] at this
    refine this.trans ?_
    calc _ ≤ √((S.q : ℝ) / 2 ^ 40) ^ 2 := pow_le_pow_left₀ (by positivity) c2 2
      _ = _ := Real.sq_sqrt (by positivity)
  · intro k s hk
    have hk' : k < 6 := by
      by_contra c
      rw [List.getElem?_eq_none (by simpa [rows] using c)] at hk; exact absurd hk (by simp)
    rcases k with _ | _ | _ | _ | _ | _ | k
    · cases hk; exact b0
    · cases hk; exact b1
    · cases hk; exact b2
    · cases hk; exact g0
    · cases hk; exact g1
    · cases hk; exact g2
    · omega

open T25.Ref.Cell T25.Ref.Cell.K
/-- The near comparison with the gauge. -/
theorem _root_.T25.Ref.Cert.TabX.nearG {D : Dat} {E : Xt} {P : PSD.Params} {cols g n K : ℕ} {R2 : ℝ} {lo hi : ℕ → ℕ} (H : TabX D E P cols g n K R2 lo hi) {Y : Config}
    (hY : ∀ i, ‖Y i‖ = 1) (sy : stationary Y) (hR : mass (Y - tabC D) ≤ R2)
    (hw : ∀ i j : Fin 25, i < j → (lo (cls D i j) : ℝ) / 10000 ≤ chord Y i j ∧ chord Y i j ≤ (hi (cls D i j) : ℝ) / 10000) :
    ∃ Q : V ≃ₗᵢ[ℝ] V, Gauge (tabC D) (Q ∘ Y - tabC D) ∧ mass (Q ∘ Y - tabC D) ≤ mass (Y - tabC D) ∧
      TabOk.lam D * mass (Q ∘ Y - tabC D) ≤ (1 + 2 * (g / 100 : ℝ)) * (energy Y - energy (tabC D)) +
        TabOk.pen D * soft (softV D) (Q ∘ Y - tabC D) - (1 + (g / 100 : ℝ)) * ∑ i, ⟪force (tabC D) i, (Q ∘ Y - tabC D) i⟫ +
        extra E (Q ∘ Y - tabC D) + pairSum (fun i j => ((CAP.slot 34 K (cls D i j) : ℕ) : ℝ) / 2 ^ 34) := by
  obtain ⟨Q, G, l⟩ := align_near H.norm hY
  refine ⟨Q, G, l, ?_⟩
  have h := H.compare (Y := Q ∘ Y) (fun i => by rw [Function.comp_apply, Q.norm_map, hY]) (stationary_map sy Q) G (l.trans hR)
    fun i j h => by rw [chord_map]; exact hw i j h
  rwa [energy_map] at h

/-- **A shell with leaves.** The comparison `D` on the shell has the same centre as the table of the list; `s`, `l` are the numbers of the additional polynomial, `S` those
of the start region. -/
theorem shell_of_leaves (sep : Sep) {D : Dat} {S : SD} {E : Xt} {P : PSD.Params} {cols m K : ℕ} {R2 : ℝ} {s : Sh} {l : Lin}
    (H : TabX D E P cols S.g m K R2 (fun _ => 5700) (fun _ => 20000)) (h : shellP D E K S.rn s l = true) (hR : (l.b : ℝ) / 2 ^ 20 ≤ R2)
    (hD : D.x = (T.D t).x) (hx : D.x = S.x) (hla : D.la = S.lam + 1100) (hp : D.W.kap = S.pen) (hs : startK S D.v = true)
    (hI : ∀ p ∈ l.I, CopyC T t s.c s.q p.C p.Q) (hW : ∀ p ∈ l.W, (∀ k ∈ p.L, CopyC T t s.c s.q k.C k.Q) ∧ ∀ k ∈ p.L', CopyC T t s.c s.q k.C k.Q)
    (inner : StepA T t ((l.a : ℝ) / 2 ^ 20))
    {cov : CovData} {lo hi : ℕ} {Ls : List Lf} (hc : covDataK cov (lanes lo) (lanes hi) = true)
    (hr : rootK S.lo S.hi lo hi = true) (hk : linkK S.lo S.hi cov.leaves Ls = true) (hl : ∀ L ∈ Ls, AccM T t S L) : StepA T t ((l.b : ℝ) / 2 ^ 20) := by
  intro p cr Y hY hm hn
  have b1 := bt h
  have b2 := bt b1.1
  have b3 := bt b1.2
  have b4 := bt b3.2
  have hu := H.unit
  have e0 : T.X t = tabC D := (tabC_x hD).symm
  change mass (Y - T.X t) ≤ _ at hm
  rw [e0] at hm
  have near' : ∀ Q : V ≃ₗᵢ[ℝ] V, mass (Q ∘ Y - tabC D) ≤ mass (Y - tabC D) → Glue.Near T.X T.R t (Q ∘ Y) := fun Q lq s σ O => by
    have a := hn s σ (Q.trans O)
    have e : (Q.trans O) ∘ Y ∘ σ = O ∘ (Q ∘ Y) ∘ σ := rfl
    rw [e] at a
    rw [e0] at a ⊢
    exact (sub_le_sub_right lq _).trans a
  by_contra cg
  obtain ⟨Q, G, lq, nr⟩ := H.nearG hY.1.2 (stationary_of_minimizes hY) (hm.trans hR) fun i j hij => ⟨by
      have := sep Y hY i j hij.ne; norm_num at this ⊢; exact this.le, by
      have := norm_sub_le (Y i) (Y j)
      rw [hY.1.2, hY.1.2] at this; unfold chord; norm_num at this ⊢; exact this⟩
  have hQ := Glue.minimizes_iso hY Q
  have hn' := near' Q lq
  have far : (l.a : ℝ) / 2 ^ 20 ≤ mass (Q ∘ Y - tabC D) := by
    by_contra far
    have k := (not_le.mp far).le
    rw [← e0] at k
    exact cg (Glue.congruent_iso Q (inner p cr (Q ∘ Y) hQ k hn'))
  have hmQ := lq.trans hm
  have dn1 : ((s.dn : ℕ) : ℝ) ≤ (262139 : ℕ) := Nat.cast_le.mpr (nb b2.2)
  have cen := (cen_sum hu b2.1).trans (pow_le_pow_left₀ (by positivity) (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast at dn1; norm_num; linarith : ((s.dn : ℝ) + 5) / 2 ^ 34 ≤ 1 / 2 ^ 16) 2)
  have hh : mass (Q ∘ Y - T.X t) ≤ 1 / 2 := by rw [e0]; exact hmQ.trans (hR.trans H.r2)
  have ex := linX_sound b4.1 cen (fun p hp => hI p hp (Q ∘ Y) hQ.1.2 hh hn')
    (fun p hp => ⟨fun k hk => (hW p hp).1 k hk (Q ∘ Y) hQ.1.2 hh hn', fun k hk => (hW p hp).2 k hk (Q ∘ Y) hQ.1.2 hh hn'⟩) far hmQ
  have b5 := bt b4.2
  have cC : ((conS D K : ℕ) : ℝ) ≤ (s.C : ℕ) := Nat.cast_le.mpr (nb b3.1)
  have g1 := nb b5.1
  have g1 : wiH l.W * 1048576 + s.C * 67108864 ≤ l.T * l.a * l.b := g1
  have g1 : ((wiH l.W : ℕ) : ℝ) * 1048576 + s.C * 67108864 ≤ (l.T : ℝ) * l.a * l.b := by exact_mod_cast g1
  have g2 := nb b5.2
  have g2 : l.b * 10000000000 ≤ S.rn * S.rn * 1048576 := g2
  have g2 : (l.b : ℝ) * 10000000000 ≤ (S.rn : ℝ) * S.rn * 1048576 := by exact_mod_cast g2
  have hb : (l.b : ℝ) / 2 ^ 20 ≤ ((S.rn : ℝ) / 100000) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith
  have pay : extra E (Q ∘ Y - tabC D) + pairSum (fun i j => ((CAP.slot 34 K (cls D i j) : ℕ) : ℝ) / 2 ^ 34) ≤ 0 := by
    rw [conS_eq]
    have v4 := div_le_div_of_nonneg_right cC (by positivity : (0 : ℝ) ≤ 2 ^ 34)
    have g3 := div_le_div_of_nonneg_right g1 (by positivity : (0 : ℝ) ≤ 2 ^ 60)
    have e : (((wiH l.W : ℕ) : ℝ) * 1048576 + s.C * 67108864) / 2 ^ 60 = ((wiH l.W : ℕ) : ℝ) / 2 ^ 40 + (s.C : ℝ) / 2 ^ 34 := by ring
    rw [e] at g3
    linarith
  obtain ⟨Q', l', I⟩ := startA sep hu hx hla hp hs hY (hm.trans hb) ⟨Q, G, lq, by linarith⟩
  have hn2 := near' Q' l'
  obtain ⟨L, hL, HL⟩ := leaf_of_start I hc hr hk
  obtain ⟨R, G', U, hRg, hG, hU, h⟩ := hl L hL
  have hU' : ∀ C q, U C q = true → Pwr (tbl S).c (tbl S).q C q (Q' ∘ Y) := fun C q h => hU C q h (Q' ∘ Y) I.min.1.2 hn2
  rcases h with h | ⟨v, h⟩
  · obtain ⟨C, Qr, c1, c2⟩ := leafN_sound I.st hRg I.tab I.ball HL hU' h
    exact cg (Glue.congruent_iso Q' (hG C Qr c1 p cr (Q' ∘ Y) I.min hn2 c2))
  · obtain ⟨C, Qr, c1, c2⟩ := leaf_sound I.st hRg I.tab I.ball HL h
    exact (endV_sound I.st hRg I.tab I.ball c2 HL hU' c1).elim

/-- The inner ball as a goal of the leaves, for a square in units of `2 ^ (-20)`. -/
theorem StepA.toBall {r a : ℕ} (h : StepA T t ((a : ℝ) / 2 ^ 20)) (k : Nat.ble (Nat.mul (Nat.mul r r) 1048576) (Nat.mul a 10000000000) = true) : BallAt T t (((r : ℝ) / 100000) ^ 2) := by
  have k := Nat.le_of_ble_eq_true k
  have k : r * r * 1048576 ≤ a * 10000000000 := k
  have k : (r : ℝ) * r * 1048576 ≤ a * 10000000000 := by exact_mod_cast k
  refine StepA.mono (T := T) (t := t) h ?_
  rw [div_pow, div_le_div_iff₀ (by norm_num) (by norm_num)]
  nlinarith [k]
end T25.Start
#print axioms T25.Start.shell_of_leaves
#print axioms T25.Start.StepA.toBall
