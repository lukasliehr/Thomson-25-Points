import T25.CpLin
import T25.CpLinPK

/-! The additional polynomial with pairs of copies is bounded by the inequalities of the shell and of the nearest table. -/

namespace T25.Start
open Finset T25.Ref T25.Ref.Cert
open scoped RealInnerProductSpace

/-- The inequality of a pair. -/
theorem pair_le {α β h m n H : ℝ} (hα : α ≤ h) (hβ : β ≤ h) (hm : 0 ≤ m) (mn : m < n) (k : 4 * (h * h) * (m * n) ≤ H * (n - m)) :
    m * (α - β) ^ 2 - n * (α + β) ^ 2 ≤ H := by
  have d : 0 < n - m := sub_pos.mpr mn
  have a : (α - β) ^ 2 ≤ (2 * h - (α + β)) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have b := mul_le_mul_of_nonneg_left a hm
  have e : (n - m) * (m * (2 * h - (α + β)) ^ 2 - n * (α + β) ^ 2) = 4 * (h * h) * (m * n) - (2 * h * m + (n - m) * (α + β)) ^ 2 := by ring
  have f : (n - m) * (m * (2 * h - (α + β)) ^ 2 - n * (α + β) ^ 2) ≤ (n - m) * H := by rw [e]; nlinarith [sq_nonneg (2 * h * m + (n - m) * (α + β))]
  linarith [le_of_mul_le_mul_left f d]

variable {c q : ℕ} {Y X : Config}

/-- The value of a pair. -/
noncomputable def paV (y : ℕ → ℝ) (p : Pa) : ℝ := (p.m : ℝ) * (∑ r ∈ range 75, (paD p r : ℝ) * y r) ^ 2 - (p.n : ℝ) * (∑ r ∈ range 75, (paS p r : ℝ) * y r) ^ 2

theorem paT_num {c q R : ℕ} {p : Pa} (h : paT c q R p = true) : (∀ r < 75, |paD p r| ≤ (32768 : ℕ) ∧ |paS p r| ≤ (32768 : ℕ)) ∧ p.m < p.n ∧ p.n ≤ 4096 ∧
    4 * (p.h * p.h) * (p.m * p.n) ≤ p.H * (p.n - p.m) := by
  have a := bt h
  have b := bt a.2
  have d := bt b.2
  have e := bt d.2
  refine ⟨fun r hr => ?_, Nat.blt_eq.mp d.1, nb e.1, nb e.2⟩
  have f := bt (al_sound b.1 hr)
  constructor
  · rw [Int.abs_eq_natAbs]; exact_mod_cast nb f.1
  · rw [Int.abs_eq_natAbs]; exact_mod_cast nb f.2

theorem outer_cut (y : ℕ → ℝ) (f : ℕ → ℤ) (hf : ∀ r < 75, |f r| ≤ (32768 : ℕ)) :
    Rep y (mz y) (Int.mul (colV f) (rowV f)) (32768 * (75 * 32768)) ((∑ r ∈ range 75, (f r : ℝ) * y r) ^ 2) := by
  let f' : ℕ → ℤ := fun r => if r < 75 then f r else 0
  have h' : ∀ r, |f' r| ≤ (32768 : ℕ) := fun r => by
    by_cases hr : r < 75
    · simp only [f', if_pos hr]; exact hf r hr
    · simp only [f', if_neg hr]; norm_num
  have e : ∀ r ∈ range 75, f' r = f r := fun r hr => if_pos (mem_range.mp hr)
  have a := Rep.outer (y := y) h' (rowV_rep y f' h')
  have c1 : (∑ r ∈ range 75, f' r * 2 ^ (60 * (225 * r))) = colV f := by rw [colV_eq]; exact sum_congr rfl fun r hr => by rw [e r hr]
  have c2 : rowV f' = rowV f := by unfold rowV; rw [smZ_eq, smZ_eq]; exact sum_congr rfl fun r hr => by rw [e r hr]
  have c3 : (∑ r ∈ range 75, (f' r : ℝ) * y r) = ∑ r ∈ range 75, (f r : ℝ) * y r := sum_congr rfl fun r hr => by rw [e r hr]
  rw [c1, c2, c3, ← sq] at a
  exact a

theorem paE_rep (y : ℕ → ℝ) {c q R : ℕ} : ∀ L : List Pa, paOk c q R L = true → Rep y (mz y) (paE L) (10 * L.length * 2 ^ 46) ((L.map (paV y)).sum)
  | [], _ => by change Rep y (mz y) 0 (10 * 0 * 2 ^ 46) _; rw [Nat.mul_zero, Nat.zero_mul]; exact Rep.zero
  | p :: L, h => by
    have a := bt h
    obtain ⟨n1, n2, n3, _⟩ := paT_num a.1
    have r1 := Rep.smul (p.m : ℤ) (K := 4096) (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast n2.le.trans n3) (outer_cut y (paD p) fun r hr => (n1 r hr).1)
    have r2 := Rep.smul (-(p.n : ℤ)) (K := 4096) (by rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast n3) (outer_cut y (paS p) fun r hr => (n1 r hr).2)
    have t := (r1.add r2).add (paE_rep y L a.2)
    have ez : paE (p :: L) = (p.m : ℤ) * Int.mul (colV (paD p)) (rowV (paD p)) + -(p.n : ℤ) * Int.mul (colV (paS p)) (rowV (paS p)) + paE L := by
      change (p.m : ℤ) * Int.mul (colV (paD p)) (rowV (paD p)) - (p.n : ℤ) * Int.mul (colV (paS p)) (rowV (paS p)) + paE L = _
      ring
    have ev : ((p :: L).map (paV y)).sum = ((p.m : ℤ) : ℝ) * (∑ r ∈ range 75, (paD p r : ℝ) * y r) ^ 2 + ((-(p.n : ℤ) : ℤ) : ℝ) * (∑ r ∈ range 75, (paS p r : ℝ) * y r) ^ 2 + (L.map (paV y)).sum := by
      rw [List.map_cons, List.sum_cons, paV]; push_cast; ring
    rw [ez, ev]
    refine Rep.mono t ?_
    rw [List.length_cons]; ring_nf; omega

theorem paOk_all (cen : ∑ r ∈ range 75, (Cell.yc X r - (Cell.kz c r : ℝ) / 2 ^ 20) ^ 2 ≤ (1 / 2 ^ 16) ^ 2) {R : ℕ}
    (hR : ∑ r ∈ range 75, Cell.yc (Y - X) r ^ 2 ≤ ((R : ℝ) / 2 ^ 20) ^ 2) : ∀ {L : List Pa}, (∀ p ∈ L, (∀ k ∈ p.L, Cell.Pwr c q k.C k.Q Y) ∧ ∀ k ∈ p.L', Cell.Pwr c q k.C k.Q Y) →
      paOk c q R L = true → (L.map (paV (Cell.yc (Y - X)))).sum ≤ (paH L : ℕ)
  | [], _, _ => by change (0 : ℝ) ≤ ((0 : ℕ) : ℝ); simp
  | p :: L, hL, h => by
    have a := bt h
    have b := bt (bt a.1).1
    obtain ⟨_, n2, _, n4⟩ := paT_num a.1
    obtain ⟨l1, l2⟩ := hL p List.mem_cons_self
    have u := wiS_sound cen l1 hR b.1
    have w := wiS_sound cen l2 hR b.2
    have t := paOk_all cen hR (fun k hk => hL k (List.mem_cons_of_mem _ hk)) a.2
    have e : ((paH (p :: L) : ℕ) : ℝ) = (p.H : ℝ) + (paH L : ℕ) := by
      change ((p.H + paH L : ℕ) : ℝ) = _; push_cast; ring
    rw [List.map_cons, List.sum_cons, e]
    refine add_le_add ?_ t
    rw [Int.cast_one, one_mul] at u w
    have n4 : ((4 * (p.h * p.h) * (p.m * p.n) : ℕ) : ℝ) ≤ ((p.H * (p.n - p.m) : ℕ) : ℝ) := Nat.cast_le.mpr n4
    rw [Nat.cast_mul (p.H), Nat.cast_sub n2.le] at n4
    have k := pair_le u w (Nat.cast_nonneg p.m) (Nat.cast_lt.mpr n2) (by push_cast at n4; exact n4)
    have e1 : ∑ r ∈ range 75, (paD p r : ℝ) * Cell.yc (Y - X) r = ∑ r ∈ range 75, (lz p.p r : ℝ) * Cell.yc (Y - X) r - ∑ r ∈ range 75, (lz p.p' r : ℝ) * Cell.yc (Y - X) r := by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun r _ => ?_
      have : ((paD p r : ℤ) : ℝ) = lz p.p r - lz p.p' r := by change ((lz p.p r - lz p.p' r : ℤ) : ℝ) = _; push_cast; ring
      rw [this]; ring
    have e2 : ∑ r ∈ range 75, (paS p r : ℝ) * Cell.yc (Y - X) r = ∑ r ∈ range 75, (lz p.p r : ℝ) * Cell.yc (Y - X) r + ∑ r ∈ range 75, (lz p.p' r : ℝ) * Cell.yc (Y - X) r := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun r _ => ?_
      have : ((paS p r : ℤ) : ℝ) = lz p.p r + lz p.p' r := by change ((lz p.p r + lz p.p' r : ℤ) : ℝ) = _; push_cast; ring
      rw [this]; ring
    rw [paV, e1, e2]; exact k

/-- **The additional polynomial is bounded on the shell** for a configuration with the least power. -/
theorem linXP_sound {E : Xt} {l : Lin} {P : List Pa} (h : linXP E c q l P = true) (cen : ∑ r ∈ range 75, (Cell.yc X r - (Cell.kz c r : ℝ) / 2 ^ 20) ^ 2 ≤ (1 / 2 ^ 16) ^ 2)
    (hI : ∀ p ∈ l.I, Cell.Pwr c q p.C p.Q Y) (hW : ∀ p ∈ l.W, (∀ k ∈ p.L, Cell.Pwr c q k.C k.Q Y) ∧ ∀ k ∈ p.L', Cell.Pwr c q k.C k.Q Y)
    (hP : ∀ p ∈ P, (∀ k ∈ p.L, Cell.Pwr c q k.C k.Q Y) ∧ ∀ k ∈ p.L', Cell.Pwr c q k.C k.Q Y)
    (h1 : (l.a : ℝ) / 2 ^ 20 ≤ mass (Y - X)) (h2 : mass (Y - X) ≤ (l.b : ℝ) / 2 ^ 20) :
    extra E (Y - X) ≤ ((wiH l.W : ℕ) : ℝ) / 2 ^ 40 + ((paH P : ℕ) : ℝ) / 2 ^ 40 - (l.T : ℝ) * l.a * l.b / 2 ^ 60 := by
  have k1 := bt h
  have k2 := bt k1.1
  have k3 := bt k2.1
  have k4 := bt k2.2
  have k5 := bt k4.2
  have k6 := bt k5.2
  have k7 := bt k6.2
  have k8 := bt k1.2
  have k9 := bt k8.2
  have k3b := bt k3.2
  have iA := itOk_all k3.1
  have hT : l.T ≤ 2 ^ 24 := nb k5.1
  have hab : l.a ≤ l.b := nb k6.1
  have hb : l.b ≤ 2 ^ 20 := nb k7.1
  have hR : ((l.b * 1048576 : ℕ) : ℝ) ≤ ((l.R * l.R : ℕ) : ℝ) := Nat.cast_le.mpr (nb k7.2)
  have cnt := Nat.blt_eq.mp k8.1
  simp only [Nat.add_eq, Nat.mul_eq] at cnt
  have eE := of_decide_eq_true k9.1
  have eK := of_decide_eq_true k9.2
  have fM := fun x hx => (formOk_all k4.1 x hx).1
  let y := Cell.yc (Y - X)
  have r1 := Rep.smul 256 (K := 256) (by simp) (itE_rep y c l.I fun p hp => ⟨(iA p hp).1, (iA p hp).2.1.1, (iA p hp).2.1.2⟩)
  have r2 := wiE_rep y l.W
  have r2b := paE_rep y P k3b.2
  have r3 := Rep.smul (l.a : ℤ) (K := 2 ^ 20) (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast hab.trans hb) (diaF_rep y (w := 2 ^ 23) fM fun p _ t _ => fd_le p.2 t)
  have r4 := Rep.smul (-((l.T * (l.a + l.b) : ℕ) : ℤ)) (K := 2 ^ 45) (by
    rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]
    have : l.T * (l.a + l.b) ≤ 2 ^ 24 * 2 ^ 21 := Nat.mul_le_mul hT (by omega)
    exact_mod_cast this) (oneE_rep y)
  have bE : 256 * itC l.I + 5 * l.W.length * 2 ^ 46 + 10 * P.length * 2 ^ 46 + 2 ^ 20 * (l.M.length * (6 * 2 ^ 23)) + 2 ^ 45 * (75 * 1) < 2 ^ 59 := by
    generalize itC l.I = A at cnt ⊢
    generalize l.W.length = B at cnt ⊢
    generalize P.length = B2 at cnt ⊢
    generalize l.M.length = C at cnt ⊢
    have hC : 0 ≤ C := Nat.zero_le C
    norm_num at cnt ⊢; linarith
  have rE := ((((r1.add r2).add r2b).add r3).add r4).read (E := E.e) bE (by
    have : ((E.e : ℕ) : ℤ) = 256 * itE c l.I + wiE l.W + paE P + (l.a : ℤ) * diaF l.M - ((l.T * (l.a + l.b) : ℕ) : ℤ) * oneE + pw 59 * ((CAP.ones 60 16875 : ℕ) : ℤ) := eE
    rw [this]; ring)
  have s1 := Row.smul (l.T : ℤ) (K := 2 ^ 24) (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast hT) (oneF_rep y)
  have s2 := Row.smul (-1) (K := 1) (by simp) (rowF_rep y (w := 2 ^ 23) fM fun p _ t _ => fd_le p.2 t)
  have rK := (s1.add s2).read (E := E.k) (by omega) (by
    have : ((E.k : ℕ) : ℤ) = (l.T : ℤ) * oneF - rowF l.M + pw 47 * ((CAP.ones 60 225 : ℕ) : ℤ) := eK
    rw [this]; ring)
  have m0 : ∑ r ∈ range 75, y r ^ 2 = mass (Y - X) := sum_sq_yc _
  have p1 : (l.I.map fun p => (∑ r ∈ range 75, ((2 * (lz p.C r - lz c r) : ℤ) : ℝ) * y r - p.k) * qs y p.n).sum ≤ 0 :=
    sum_nonpos' fun p hp => mul_nonpos_of_nonpos_of_nonneg (by linarith [it_le cen (hI p hp) (iA p hp).2.2]) (qs_nonneg y (iA p hp).1)
  have p2 := wiOk_all cen (R := l.R) (by
    rw [m0]; refine h2.trans ?_
    push_cast at hR
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num at hR ⊢; linarith) hW k3b.1
  have p2b := paOk_all cen (R := l.R) (by
    rw [m0]; refine h2.trans ?_
    push_cast at hR
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num at hR ⊢; linarith) hP k3b.2
  have p3 := qs_nonneg y k4.1
  rw [extra_eq, rE, rK, m0]
  change (l.W.map fun p => (∑ r ∈ range 75, (lz p.v r : ℝ) * y r) ^ 2).sum ≤ _ at p2
  generalize (l.I.map fun p => (∑ r ∈ range 75, ((2 * (lz p.C r - lz c r) : ℤ) : ℝ) * y r - p.k) * qs y p.n).sum = S1 at *
  change (P.map (paV y)).sum ≤ _ at p2b
  generalize (P.map (paV y)).sum = S3 at *
  generalize ((paH P : ℕ) : ℝ) = H2 at *
  generalize (l.W.map fun p => (∑ r ∈ range 75, (lz p.v r : ℝ) * y r) ^ 2).sum = S2 at *
  generalize qs y l.M = M at *
  generalize mass (Y - X) = μ at *
  generalize ((wiH l.W : ℕ) : ℝ) = H at *
  have q1 : 0 ≤ (μ - (l.a : ℝ) / 2 ^ 20) * M := mul_nonneg (by linarith) p3
  have q2 : 0 ≤ (l.T : ℝ) * ((μ - (l.a : ℝ) / 2 ^ 20) * ((l.b : ℝ) / 2 ^ 20 - μ)) := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (by linarith))
  have id : (((256 : ℤ) : ℝ) * S1 + S2 + S3 + ((l.a : ℤ) : ℝ) * M + ((-((l.T * (l.a + l.b) : ℕ) : ℤ) : ℤ) : ℝ) * μ) / 2 ^ 40 + μ * (((l.T : ℤ) : ℝ) * μ + (((-1 : ℤ)) : ℝ) * M) / 2 ^ 20 =
      S1 / 2 ^ 32 + S2 / 2 ^ 40 + S3 / 2 ^ 40 - ((μ - (l.a : ℝ) / 2 ^ 20) * M) / 2 ^ 20 - ((l.T : ℝ) * ((μ - (l.a : ℝ) / 2 ^ 20) * ((l.b : ℝ) / 2 ^ 20 - μ))) / 2 ^ 20 -
        (l.T : ℝ) * l.a * l.b / 2 ^ 60 := by push_cast; ring
  rw [id]
  have w1 := div_nonneg q1 (by positivity : (0 : ℝ) ≤ 2 ^ 20)
  have w2 := div_nonneg q2 (by positivity : (0 : ℝ) ≤ 2 ^ 20)
  have w3 := div_le_div_of_nonneg_right p1 (by positivity : (0 : ℝ) ≤ 2 ^ 32)
  have w4 := div_le_div_of_nonneg_right p2 (by positivity : (0 : ℝ) ≤ 2 ^ 40)
  have w5 := div_le_div_of_nonneg_right p2b (by positivity : (0 : ℝ) ≤ 2 ^ 40)
  rw [zero_div] at w3
  linarith
end T25.Start
#print axioms T25.Start.linXP_sound
