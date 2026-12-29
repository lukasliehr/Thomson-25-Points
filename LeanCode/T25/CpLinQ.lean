import T25.CpLinP
import T25.CpLinQK

/-! The additional polynomial with products of the inequalities of two copies is bounded by the inequalities of the shell and of the nearest table. -/

namespace T25.Start
open Finset T25.Ref T25.Ref.Cert
open scoped RealInnerProductSpace

variable {c q : ℕ} {Y X : Config}

/-- The value of a product. -/
noncomputable def pqV (y : ℕ → ℝ) (p : Pq) : ℝ := (p.k : ℝ) * (∑ r ∈ range 75, (pqD p r : ℝ) * y r) ^ 2 - (p.k : ℝ) * (∑ r ∈ range 75, (pqS p r : ℝ) * y r) ^ 2

theorem pqT_num {c q R : ℕ} {p : Pq} (h : pqT c q R p = true) : (∀ r < 75, |pqD p r| ≤ (32768 : ℕ) ∧ |pqS p r| ≤ (32768 : ℕ)) ∧ p.k ≤ 4096 := by
  have a := bt h
  have b := bt a.2
  refine ⟨fun r hr => ?_, nb b.2⟩
  have f := bt (al_sound b.1 hr)
  constructor
  · rw [Int.abs_eq_natAbs]; exact_mod_cast nb f.1
  · rw [Int.abs_eq_natAbs]; exact_mod_cast nb f.2

theorem pqE_rep (y : ℕ → ℝ) {c q R : ℕ} : ∀ L : List Pq, pqOk c q R L = true → Rep y (mz y) (pqE L) (10 * L.length * 2 ^ 46) ((L.map (pqV y)).sum)
  | [], _ => by change Rep y (mz y) 0 (10 * 0 * 2 ^ 46) _; rw [Nat.mul_zero, Nat.zero_mul]; exact Rep.zero
  | p :: L, h => by
    have a := bt h
    obtain ⟨n1, n3⟩ := pqT_num a.1
    have r1 := Rep.smul (p.k : ℤ) (K := 4096) (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast n3) (outer_cut y (pqD p) fun r hr => (n1 r hr).1)
    have r2 := Rep.smul (-(p.k : ℤ)) (K := 4096) (by rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast n3) (outer_cut y (pqS p) fun r hr => (n1 r hr).2)
    have t := (r1.add r2).add (pqE_rep y L a.2)
    have ez : pqE (p :: L) = (p.k : ℤ) * Int.mul (colV (pqD p)) (rowV (pqD p)) + -(p.k : ℤ) * Int.mul (colV (pqS p)) (rowV (pqS p)) + pqE L := by
      change (p.k : ℤ) * Int.mul (colV (pqD p)) (rowV (pqD p)) - (p.k : ℤ) * Int.mul (colV (pqS p)) (rowV (pqS p)) + pqE L = _
      ring
    have ev : ((p :: L).map (pqV y)).sum = ((p.k : ℤ) : ℝ) * (∑ r ∈ range 75, (pqD p r : ℝ) * y r) ^ 2 + ((-(p.k : ℤ) : ℤ) : ℝ) * (∑ r ∈ range 75, (pqS p r : ℝ) * y r) ^ 2 + (L.map (pqV y)).sum := by
      rw [List.map_cons, List.sum_cons, pqV]; push_cast; ring
    rw [ez, ev]
    refine Rep.mono t ?_
    rw [List.length_cons]; ring_nf; omega

theorem qx_rep (y : ℕ → ℝ) {R : ℕ} {L : List Pq} {x : Qx} (h : qxT R L x = true) :
    Rep y (mz y) (-(x.n : ℤ) * Int.mul (colV (lz x.v)) (rowV (lz x.v))) (5 * 2 ^ 46) (((-(x.n : ℤ) : ℤ) : ℝ) * (∑ r ∈ range 75, (lz x.v r : ℝ) * y r) ^ 2) := by
  have a := bt h
  have b := bt a.1
  have d := bt b.2
  refine Rep.mono (Rep.smul (-(x.n : ℤ)) (K := 4096) (by rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast nb d.2) (outer_cut y (lz x.v) fun r hr => ?_)) (by norm_num)
  rw [Int.abs_eq_natAbs]; exact_mod_cast nb (al_sound b.1 hr)

/-- The sum of the products before the linear terms are paid. -/
theorem pqOk_all (cen : ∑ r ∈ range 75, (Cell.yc X r - (Cell.kz c r : ℝ) / 2 ^ 20) ^ 2 ≤ (1 / 2 ^ 16) ^ 2) {R : ℕ}
    (hR : ∑ r ∈ range 75, Cell.yc (Y - X) r ^ 2 ≤ ((R : ℝ) / 2 ^ 20) ^ 2) : ∀ {L : List Pq}, (∀ p ∈ L, (∀ k ∈ p.L, Cell.Pwr c q k.C k.Q Y) ∧ ∀ k ∈ p.L', Cell.Pwr c q k.C k.Q Y) →
      pqOk c q R L = true → (L.map (pqV (Cell.yc (Y - X)))).sum ≤ 4 * (pqH L : ℕ) - 4 * ∑ r ∈ range 75, (pqL L r : ℝ) * Cell.yc (Y - X) r
  | [], _, _ => by
    have e : ∑ r ∈ range 75, (pqL [] r : ℝ) * Cell.yc (Y - X) r = 0 := sum_eq_zero fun r _ => by change ((0 : ℤ) : ℝ) * _ = 0; simp
    rw [e]; change (0 : ℝ) ≤ 4 * ((0 : ℕ) : ℝ) - 4 * 0; simp
  | p :: L, hL, h => by
    have a := bt h
    have b := bt (bt a.1).1
    obtain ⟨l1, l2⟩ := hL p List.mem_cons_self
    have u := wiS_sound cen l1 hR b.1
    have w := wiS_sound cen l2 hR b.2
    have t := pqOk_all cen hR (fun k hk => hL k (List.mem_cons_of_mem _ hk)) a.2
    rw [Int.cast_one, one_mul] at u w
    have e : ((pqH (p :: L) : ℕ) : ℝ) = (p.k : ℝ) * (p.h * p.h') + (pqH L : ℕ) := by
      change ((p.k * (p.h * p.h') + pqH L : ℕ) : ℝ) = _; push_cast; ring
    have e0 : ∑ r ∈ range 75, (pqL (p :: L) r : ℝ) * Cell.yc (Y - X) r = (p.k : ℝ) * (p.h * ∑ r ∈ range 75, (lz p.p' r : ℝ) * Cell.yc (Y - X) r +
        p.h' * ∑ r ∈ range 75, (lz p.p r : ℝ) * Cell.yc (Y - X) r) + ∑ r ∈ range 75, (pqL L r : ℝ) * Cell.yc (Y - X) r := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun r _ => ?_
      have : ((pqL (p :: L) r : ℤ) : ℝ) = p.k * (p.h * lz p.p' r + p.h' * lz p.p r) + pqL L r := by
        change (((p.k : ℤ) * ((p.h : ℤ) * lz p.p' r + (p.h' : ℤ) * lz p.p r) + pqL L r : ℤ) : ℝ) = _; push_cast; ring
      rw [this]; ring
    have e1 : ∑ r ∈ range 75, (pqD p r : ℝ) * Cell.yc (Y - X) r = ∑ r ∈ range 75, (lz p.p r : ℝ) * Cell.yc (Y - X) r - ∑ r ∈ range 75, (lz p.p' r : ℝ) * Cell.yc (Y - X) r := by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun r _ => ?_
      have : ((pqD p r : ℤ) : ℝ) = lz p.p r - lz p.p' r := by change ((lz p.p r - lz p.p' r : ℤ) : ℝ) = _; push_cast; ring
      rw [this]; ring
    have e2 : ∑ r ∈ range 75, (pqS p r : ℝ) * Cell.yc (Y - X) r = ∑ r ∈ range 75, (lz p.p r : ℝ) * Cell.yc (Y - X) r + ∑ r ∈ range 75, (lz p.p' r : ℝ) * Cell.yc (Y - X) r := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun r _ => ?_
      have : ((pqS p r : ℤ) : ℝ) = lz p.p r + lz p.p' r := by change ((lz p.p r + lz p.p' r : ℤ) : ℝ) = _; push_cast; ring
      rw [this]; ring
    rw [List.map_cons, List.sum_cons, e, e0, pqV, e1, e2]
    generalize ∑ r ∈ range 75, (lz p.p r : ℝ) * Cell.yc (Y - X) r = A at *
    generalize ∑ r ∈ range 75, (lz p.p' r : ℝ) * Cell.yc (Y - X) r = B at *
    have k := mul_nonneg (Nat.cast_nonneg (α := ℝ) p.k) (mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr w))
    linarith

/-- **The products with their linear terms.** -/
theorem pq_all (cen : ∑ r ∈ range 75, (Cell.yc X r - (Cell.kz c r : ℝ) / 2 ^ 20) ^ 2 ≤ (1 / 2 ^ 16) ^ 2) {R : ℕ}
    (hR : ∑ r ∈ range 75, Cell.yc (Y - X) r ^ 2 ≤ ((R : ℝ) / 2 ^ 20) ^ 2) {L : List Pq} {x : Qx} (hL : ∀ p ∈ L, (∀ k ∈ p.L, Cell.Pwr c q k.C k.Q Y) ∧ ∀ k ∈ p.L', Cell.Pwr c q k.C k.Q Y)
    (h : pqOk c q R L = true) (hx : qxT R L x = true) :
    (L.map (pqV (Cell.yc (Y - X)))).sum + -((x.n : ℤ) : ℝ) * (∑ r ∈ range 75, (lz x.v r : ℝ) * Cell.yc (Y - X) r) ^ 2 ≤ x.H := by
  have a := pqOk_all cen hR hL h
  have b := bt hx
  have d := bt b.2
  have n1 : 1 ≤ x.n := nb (bt (bt b.1).2).1
  have h1 : ((ssq (fun r => Int.sub (pqL L r) (Int.mul (Int.ofNat x.a) (lz x.v r))) 75 : ℕ) : ℝ) ≤ (x.w : ℝ) ^ 2 := by rw [sq]; exact_mod_cast nb d.1
  rw [ssq_eq] at h1
  have h2 : 4194304 * x.n * pqH L + (4194304 * (x.a * x.a) + 4 * x.n * (x.w * R)) ≤ x.H * x.n * 1048576 := nb d.2
  have h2 : 4194304 * (x.n : ℝ) * (pqH L : ℕ) + (4194304 * ((x.a : ℝ) * x.a) + 4 * (x.n : ℝ) * ((x.w : ℝ) * R)) ≤ (x.H : ℝ) * x.n * 1048576 := by exact_mod_cast h2
  have f := (abs_le.mp (cs (by positivity) (by positivity) h1 hR)).1
  have e : ∑ r ∈ range 75, ((Int.sub (pqL L r) (Int.mul (Int.ofNat x.a) (lz x.v r)) : ℤ) : ℝ) * Cell.yc (Y - X) r =
      ∑ r ∈ range 75, (pqL L r : ℝ) * Cell.yc (Y - X) r - x.a * ∑ r ∈ range 75, (lz x.v r : ℝ) * Cell.yc (Y - X) r := by
    rw [mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun r _ => ?_
    have : ((Int.sub (pqL L r) (Int.mul (Int.ofNat x.a) (lz x.v r)) : ℤ) : ℝ) = pqL L r - x.a * lz x.v r := by
      change ((pqL L r - (x.a : ℤ) * lz x.v r : ℤ) : ℝ) = _; push_cast; ring
    rw [this]; ring
  rw [e] at f
  generalize ∑ r ∈ range 75, (pqL L r : ℝ) * Cell.yc (Y - X) r = A at *
  generalize ∑ r ∈ range 75, (lz x.v r : ℝ) * Cell.yc (Y - X) r = B at *
  generalize (L.map (pqV (Cell.yc (Y - X)))).sum = S at *
  generalize ((pqH L : ℕ) : ℝ) = H at *
  have n0 : (0 : ℝ) < x.n := by exact_mod_cast n1
  push_cast
  have s : 0 ≤ (x.n * B + 2 * x.a) ^ 2 := sq_nonneg _
  refine le_of_mul_le_mul_left ?_ n0
  have g := mul_le_mul_of_nonneg_left f n0.le
  have a := mul_le_mul_of_nonneg_left a n0.le
  nlinarith

/-- **The additional polynomial is bounded on the shell** for a configuration with the least power. -/
theorem linXQ_sound {E : Xt} {l : Lin} {P : List Pa} {Q : List Pq} {x : Qx} (h : linXQ E c q l P Q x = true) (cen : ∑ r ∈ range 75, (Cell.yc X r - (Cell.kz c r : ℝ) / 2 ^ 20) ^ 2 ≤ (1 / 2 ^ 16) ^ 2)
    (hI : ∀ p ∈ l.I, Cell.Pwr c q p.C p.Q Y) (hW : ∀ p ∈ l.W, (∀ k ∈ p.L, Cell.Pwr c q k.C k.Q Y) ∧ ∀ k ∈ p.L', Cell.Pwr c q k.C k.Q Y)
    (hP : ∀ p ∈ P, (∀ k ∈ p.L, Cell.Pwr c q k.C k.Q Y) ∧ ∀ k ∈ p.L', Cell.Pwr c q k.C k.Q Y)
    (hQ : ∀ p ∈ Q, (∀ k ∈ p.L, Cell.Pwr c q k.C k.Q Y) ∧ ∀ k ∈ p.L', Cell.Pwr c q k.C k.Q Y)
    (h1 : (l.a : ℝ) / 2 ^ 20 ≤ mass (Y - X)) (h2 : mass (Y - X) ≤ (l.b : ℝ) / 2 ^ 20) :
    extra E (Y - X) ≤ ((wiH l.W : ℕ) : ℝ) / 2 ^ 40 + ((paH P : ℕ) : ℝ) / 2 ^ 40 + (x.H : ℝ) / 2 ^ 40 - (l.T : ℝ) * l.a * l.b / 2 ^ 60 := by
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
  have k3c := bt k3b.2
  have k3d := bt k3c.2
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
  have r2b := paE_rep y P k3c.1
  have r2c := pqE_rep y Q k3d.1
  have r2d := qx_rep y k3d.2
  have r3 := Rep.smul (l.a : ℤ) (K := 2 ^ 20) (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast hab.trans hb) (diaF_rep y (w := 2 ^ 23) fM fun p _ t _ => fd_le p.2 t)
  have r4 := Rep.smul (-((l.T * (l.a + l.b) : ℕ) : ℤ)) (K := 2 ^ 45) (by
    rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]
    have : l.T * (l.a + l.b) ≤ 2 ^ 24 * 2 ^ 21 := Nat.mul_le_mul hT (by omega)
    exact_mod_cast this) (oneE_rep y)
  have bE : 256 * itC l.I + 5 * l.W.length * 2 ^ 46 + 10 * P.length * 2 ^ 46 + (10 * Q.length * 2 ^ 46 + 5 * 2 ^ 46) + 2 ^ 20 * (l.M.length * (6 * 2 ^ 23)) + 2 ^ 45 * (75 * 1) < 2 ^ 59 := by
    generalize itC l.I = A at cnt ⊢
    generalize l.W.length = B at cnt ⊢
    generalize P.length = B2 at cnt ⊢
    generalize Q.length = B3 at cnt ⊢
    generalize l.M.length = C at cnt ⊢
    have hC : 0 ≤ C := Nat.zero_le C
    norm_num at cnt ⊢; linarith
  have rE := (((((r1.add r2).add r2b).add (r2c.add r2d)).add r3).add r4).read (E := E.e) bE (by
    have : ((E.e : ℕ) : ℤ) = 256 * itE c l.I + wiE l.W + paE P + (pqE Q - (x.n : ℤ) * Int.mul (colV (lz x.v)) (rowV (lz x.v))) + (l.a : ℤ) * diaF l.M - ((l.T * (l.a + l.b) : ℕ) : ℤ) * oneE + pw 59 * ((CAP.ones 60 16875 : ℕ) : ℤ) := eE
    rw [this]; ring)
  have s1 := Row.smul (l.T : ℤ) (K := 2 ^ 24) (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast hT) (oneF_rep y)
  have s2 := Row.smul (-1) (K := 1) (by simp) (rowF_rep y (w := 2 ^ 23) fM fun p _ t _ => fd_le p.2 t)
  have rK := (s1.add s2).read (E := E.k) (by clear bE rE; omega) (by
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
    norm_num at hR ⊢; linarith) hP k3c.1
  have p2c := pq_all cen (R := l.R) (by
    rw [m0]; refine h2.trans ?_
    push_cast at hR
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num at hR ⊢; linarith) hQ k3d.1 k3d.2
  have p3 := qs_nonneg y k4.1
  rw [extra_eq, rE, rK, m0]
  change (l.W.map fun p => (∑ r ∈ range 75, (lz p.v r : ℝ) * y r) ^ 2).sum ≤ _ at p2
  generalize (l.I.map fun p => (∑ r ∈ range 75, ((2 * (lz p.C r - lz c r) : ℤ) : ℝ) * y r - p.k) * qs y p.n).sum = S1 at *
  change (P.map (paV y)).sum ≤ _ at p2b
  generalize (P.map (paV y)).sum = S3 at *
  generalize ((paH P : ℕ) : ℝ) = H2 at *
  change (Q.map (pqV y)).sum + -((x.n : ℤ) : ℝ) * (∑ r ∈ range 75, (lz x.v r : ℝ) * y r) ^ 2 ≤ _ at p2c
  generalize (Q.map (pqV y)).sum = S4 at *
  generalize (∑ r ∈ range 75, (lz x.v r : ℝ) * y r) ^ 2 = S5 at *
  generalize (x.H : ℝ) = H3 at *
  generalize (l.W.map fun p => (∑ r ∈ range 75, (lz p.v r : ℝ) * y r) ^ 2).sum = S2 at *
  generalize qs y l.M = M at *
  generalize mass (Y - X) = μ at *
  generalize ((wiH l.W : ℕ) : ℝ) = H at *
  have q1 : 0 ≤ (μ - (l.a : ℝ) / 2 ^ 20) * M := mul_nonneg (by linarith) p3
  have q2 : 0 ≤ (l.T : ℝ) * ((μ - (l.a : ℝ) / 2 ^ 20) * ((l.b : ℝ) / 2 ^ 20 - μ)) := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (by linarith))
  have id : (((256 : ℤ) : ℝ) * S1 + S2 + S3 + (S4 + ((-(x.n : ℤ) : ℤ) : ℝ) * S5) + ((l.a : ℤ) : ℝ) * M + ((-((l.T * (l.a + l.b) : ℕ) : ℤ) : ℤ) : ℝ) * μ) / 2 ^ 40 + μ * (((l.T : ℤ) : ℝ) * μ + (((-1 : ℤ)) : ℝ) * M) / 2 ^ 20 =
      S1 / 2 ^ 32 + S2 / 2 ^ 40 + S3 / 2 ^ 40 + (S4 + -((x.n : ℤ) : ℝ) * S5) / 2 ^ 40 - ((μ - (l.a : ℝ) / 2 ^ 20) * M) / 2 ^ 20 - ((l.T : ℝ) * ((μ - (l.a : ℝ) / 2 ^ 20) * ((l.b : ℝ) / 2 ^ 20 - μ))) / 2 ^ 20 -
        (l.T : ℝ) * l.a * l.b / 2 ^ 60 := by push_cast; ring
  rw [id]
  have w1 := div_nonneg q1 (by positivity : (0 : ℝ) ≤ 2 ^ 20)
  have w2 := div_nonneg q2 (by positivity : (0 : ℝ) ≤ 2 ^ 20)
  have w3 := div_le_div_of_nonneg_right p1 (by positivity : (0 : ℝ) ≤ 2 ^ 32)
  have w4 := div_le_div_of_nonneg_right p2 (by positivity : (0 : ℝ) ≤ 2 ^ 40)
  have w5 := div_le_div_of_nonneg_right p2b (by positivity : (0 : ℝ) ≤ 2 ^ 40)
  have w6 := div_le_div_of_nonneg_right p2c (by positivity : (0 : ℝ) ≤ 2 ^ 40)
  rw [zero_div] at w3
  linarith
end T25.Start
#print axioms T25.Start.linXQ_sound
