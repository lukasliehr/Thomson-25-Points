import T25.CpLinQ
import T25.CsLinK
import T25.CsP

/-! The additional polynomial with the square of one form is bounded by the inequalities of the shell and of the nearest table. -/

namespace T25.Start
open Finset T25.Ref T25.Ref.Cert
open scoped RealInnerProductSpace

variable {c q : ℕ} {Y X : Config}

/-- The form. -/
noncomputable def sxL (b : ℕ) (y : ℕ → ℝ) : ℝ := ∑ s ∈ range 225, (dec 60 32 b s : ℝ) * mz y s

theorem extraS_eq (E : Xs) (d : Config) : extraS E d = extra E.toXt d - sxL E.b (Cell.yc d) ^ 2 / 2 ^ 40 := by
  have a : ∀ i : Fin 25, dots (ringAr ℝ) 60 32 E.b (m9 (Cert.v3 (d i))) (9 * i) = ∑ t ∈ range 9, (dec 60 32 E.b (9 * i + t) : ℝ) * mz (Cell.yc d) (9 * i + t) :=
    fun i => dots_mz 60 32 E.b d i (9 * i)
  have b : sxL E.b (Cell.yc d) = ∑ i : Fin 25, dots (ringAr ℝ) 60 32 E.b (m9 (Cert.v3 (d i))) (9 * i) := by
    rw [sxL, sum_nine]; exact sum_congr rfl fun i _ => (a i).symm
  have e : ∑ i : Fin 25, ∑ j : Fin 25, xpS (ringAr ℝ) (xRow E.toXt i) E.k E.b i j (Cert.v3 (d i)) (Cert.v3 (d j)) =
      ∑ i : Fin 25, ∑ j : Fin 25, xpP (ringAr ℝ) (xRow E.toXt i) E.k i j (Cert.v3 (d i)) (Cert.v3 (d j)) - 2 ^ 131 * sxL E.b (Cell.yc d) ^ 2 := by
    rw [b, sq, sum_mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [xpS_eq, pw_cast]; push_cast; ring
  rw [extraS, e, extra]; ring

theorem mz_split (y : ℕ → ℝ) (f : ℕ → ℝ) : ∑ s ∈ range 225, f s * mz y s =
    ∑ r ∈ range 75, f (9 * (r / 3) + r % 3) * y r + ∑ i ∈ range 25, ∑ t ∈ range 6, f (9 * i + (3 + t)) * (y (3 * i + rA t) * y (3 * i + cB t)) := by
  have n : ∀ n, ∑ s ∈ range (9 * n), f s * mz y s = ∑ r ∈ range (3 * n), f (9 * (r / 3) + r % 3) * y r + ∑ i ∈ range n, ∑ t ∈ range 6, f (9 * i + (3 + t)) * (y (3 * i + rA t) * y (3 * i + cB t)) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, sum_range_add, ih, Nat.mul_succ, sum_range_add _ (3 * n) 3, sum_range_succ (fun i => ∑ t ∈ range 6, f (9 * i + (3 + t)) * (y (3 * i + rA t) * y (3 * i + cB t))) n,
        show 9 = 3 + 6 from rfl, sum_range_add _ 3 6]
      have h1 : ∑ x ∈ range 3, f ((3 + 6) * n + x) * mz y ((3 + 6) * n + x) = ∑ x ∈ range 3, f ((3 + 6) * ((3 * n + x) / 3) + (3 * n + x) % 3) * y (3 * n + x) := sum_congr rfl fun x hx => by
        have hx := mem_range.mp hx
        rw [show 3 + 6 = 9 from rfl, mz_lo y n hx, show (3 * n + x) / 3 = n by omega, show (3 * n + x) % 3 = x by omega]
      have h2 : ∑ x ∈ range 6, f ((3 + 6) * n + (3 + x)) * mz y ((3 + 6) * n + (3 + x)) = ∑ t ∈ range 6, f ((3 + 6) * n + (3 + t)) * (y (3 * n + rA t) * y (3 * n + cB t)) := sum_congr rfl fun x hx => by
        rw [show 3 + 6 = 9 from rfl, mz_hi y n (mem_range.mp hx)]
      rw [h1, h2]; ring
  exact n 25

theorem sxE_rep (y : ℕ → ℝ) {s : Sx} {b : ℕ} (h : ∀ i < 25, ∀ t < 6, |sxQ s b i t| ≤ (281474976710656 : ℕ)) :
    Rep y (mz y) (sxE s b) (25 * (6 * 281474976710656)) (∑ i ∈ range 25, ∑ t ∈ range 6, (sxQ s b i t : ℝ) * (y (3 * i + rA t) * y (3 * i + cB t))) :=
  Rep.smZ fun i hi => Rep.smZ fun t ht => by
    have h1 := rA_lt ht
    have h2 := cB_lt ht
    have := Rep.single (y := y) (m := mz y) (k := 3 * i + rA t) (l := 9 * i + cB t) (by omega) (by omega) (sxQ s b i t) (h i hi t ht)
    rw [mz_lo y i h2] at this
    rw [pw_cast]; exact this

theorem sxT_num {c R b : ℕ} {L : List Pq} {s : Sx} (h : sxT c R b L s = true) : (∀ i < 25, |sxN s.nu i| ≤ (s.N : ℕ)) ∧ (∀ i < 25, ∀ t < 6, |sxQ s b i t| ≤ (281474976710656 : ℕ)) := by
  have a := (bt (bt h).1).1
  constructor
  · intro i hi
    rw [Int.abs_eq_natAbs]; exact_mod_cast nb (bt (al_sound a hi)).1
  · intro i hi t ht
    rw [Int.abs_eq_natAbs]; exact_mod_cast nb (al_sound (bt (al_sound a hi)).2 ht)

/-- The quadratic terms of the point `i`. -/
theorem sxQ_point (y : ℕ → ℝ) (s : Sx) (b i : ℕ) : ∑ t ∈ range 6, (sxQ s b i t : ℝ) * (y (3 * i + rA t) * y (3 * i + cB t)) =
    (sxN s.nu i : ℝ) * ∑ k ∈ range 3, y (3 * i + k) ^ 2 - 2 * s.g * ∑ t ∈ range 6, (sxM b i t : ℝ) * (y (3 * i + rA t) * y (3 * i + cB t)) := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := rA_val
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := cB_val
  have e : ∀ t, ((sxQ s b i t : ℤ) : ℝ) = ((cond (Nat.beq (rA t) (cB t)) (sxN s.nu i) 0 : ℤ) : ℝ) - 2 * s.g * sxM b i t := fun t => by
    change ((cond (Nat.beq (rA t) (cB t)) (sxN s.nu i) 0 - ((2 * s.g : ℕ) : ℤ) * sxM b i t : ℤ) : ℝ) = _; push_cast; ring
  simp only [sum_range_succ, sum_range_zero, zero_add, e, a0, a1, a2, a3, a4, a5, b0, b1, b2, b3, b4, b5]
  have t0 : Nat.beq 0 0 = true := rfl
  have t1 : Nat.beq 1 1 = true := rfl
  have t2 : Nat.beq 2 2 = true := rfl
  have t3 : Nat.beq 0 1 = false := rfl
  have t4 : Nat.beq 0 2 = false := rfl
  have t5 : Nat.beq 1 2 = false := rfl
  simp only [t0, t1, t2, t3, t4, t5, cond_true, cond_false, Int.cast_zero]
  ring

theorem sum_three (F : ℕ → ℝ) : ∑ r ∈ range 75, F r = ∑ i ∈ range 25, ∑ k ∈ range 3, F (3 * i + k) := by
  have n : ∀ n, ∑ r ∈ range (3 * n), F r = ∑ i ∈ range n, ∑ k ∈ range 3, F (3 * i + k) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ (fun i => ∑ k ∈ range 3, F (3 * i + k)) n]
  exact n 25

theorem unit_at {X : Config} (hX : ∀ i, ‖X i‖ = 1) {i : ℕ} (hi : i < 25) : ∑ k ∈ range 3, Cell.yc X (3 * i + k) ^ 2 = 1 := by
  have a := nn_v3 (X ⟨i, hi⟩)
  rw [hX ⟨i, hi⟩] at a
  have e : ∀ k : Fin 3, Cell.yc X (3 * i + k) = X ⟨i, hi⟩ k := fun k => yc_at X ⟨i, hi⟩ k
  have e0 : Cell.yc X (3 * i + 0) = _ := e 0
  have e1 : Cell.yc X (3 * i + 1) = _ := e 1
  have e2 : Cell.yc X (3 * i + 2) = _ := e 2
  simp only [sum_range_succ, sum_range_zero, zero_add, e0, e1, e2]
  simp only [Cert.nn, Cert.v3] at a
  norm_num at a ⊢
  linarith

/-- **The products and the square of the form.** -/
theorem sx_all (cen : ∑ r ∈ range 75, (Cell.yc X r - (Cell.kz c r : ℝ) / 2 ^ 20) ^ 2 ≤ (1 / 2 ^ 16) ^ 2) (hX : ∀ i, ‖X i‖ = 1) (hY : ∀ i, ‖Y i‖ = 1) {R b : ℕ}
    (hR : ∑ r ∈ range 75, Cell.yc (Y - X) r ^ 2 ≤ ((R : ℝ) / 2 ^ 20) ^ 2) {L : List Pq} {s : Sx} (hL : ∀ p ∈ L, (∀ k ∈ p.L, Cell.Pwr c q k.C k.Q Y) ∧ ∀ k ∈ p.L', Cell.Pwr c q k.C k.Q Y)
    (h : pqOk c q R L = true) (hx : sxT c R b L s = true) :
    (L.map (pqV (Cell.yc (Y - X)))).sum + ∑ i ∈ range 25, ∑ t ∈ range 6, (sxQ s b i t : ℝ) * (Cell.yc (Y - X) (3 * i + rA t) * Cell.yc (Y - X) (3 * i + cB t)) -
      sxL b (Cell.yc (Y - X)) ^ 2 ≤ s.H := by
  have a := pqOk_all cen hR hL h
  obtain ⟨nN, _⟩ := sxT_num hx
  have b0 := bt hx
  have b1 := bt b0.1
  have h1 : ((ssq (sxR c b L s) 75 : ℕ) : ℝ) ≤ (s.w : ℝ) ^ 2 := by rw [sq]; exact_mod_cast nb b1.2
  rw [ssq_eq] at h1
  have h2 : 1099511627776 * (4 * pqH L + s.g * s.g) + (s.w * R + 32 * (s.N * R)) ≤ 1099511627776 * s.H := nb b0.2
  have h2 : 1099511627776 * (4 * ((pqH L : ℕ) : ℝ) + s.g * s.g) + (s.w * R + 32 * (s.N * R)) ≤ 1099511627776 * s.H := by exact_mod_cast h2
  have f := (abs_le.mp (cs (by positivity) (by positivity) h1 hR)).2
  have e : ∑ r ∈ range 75, ((sxR c b L s r : ℤ) : ℝ) * Cell.yc (Y - X) r = 1048576 * (2 * s.g * ∑ r ∈ range 75, (sxB b r : ℝ) * Cell.yc (Y - X) r -
      4 * ∑ r ∈ range 75, (pqL L r : ℝ) * Cell.yc (Y - X) r) - 2 * ∑ r ∈ range 75, (sxN s.nu (r / 3) : ℝ) * (Cell.kz c r : ℝ) * Cell.yc (Y - X) r := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    have : ((sxR c b L s r : ℤ) : ℝ) = 1048576 * (2 * s.g * sxB b r - 4 * pqL L r) - 2 * sxN s.nu (r / 3) * Cell.kz c r := by
      change ((1048576 * (((2 * s.g : ℕ) : ℤ) * sxB b r - 4 * pqL L r) - 2 * sxN s.nu (r / 3) * lz c r : ℤ) : ℝ) = _
      rw [lz_eq]; push_cast; ring
    rw [this]; ring
  -- the points lie on the sphere
  have sp : ∀ i < 25, ∑ k ∈ range 3, Cell.yc (Y - X) (3 * i + k) ^ 2 = -2 * ∑ k ∈ range 3, Cell.yc X (3 * i + k) * Cell.yc (Y - X) (3 * i + k) := fun i hi => by
    have u := unit_at hX hi
    have v := unit_at hY hi
    have d : ∀ r, Cell.yc Y r = Cell.yc X r + Cell.yc (Y - X) r := fun r => by
      have : Cell.yc (Y - X) r = Cell.yc Y r - Cell.yc X r := rfl
      rw [this]; ring
    simp only [sum_range_succ, sum_range_zero, zero_add, d] at u v ⊢
    linarith
  have hq : ∑ i ∈ range 25, ∑ t ∈ range 6, (sxQ s b i t : ℝ) * (Cell.yc (Y - X) (3 * i + rA t) * Cell.yc (Y - X) (3 * i + cB t)) =
      -2 * ∑ r ∈ range 75, (sxN s.nu (r / 3) : ℝ) * Cell.yc X r * Cell.yc (Y - X) r -
        2 * s.g * ∑ i ∈ range 25, ∑ t ∈ range 6, (sxM b i t : ℝ) * (Cell.yc (Y - X) (3 * i + rA t) * Cell.yc (Y - X) (3 * i + cB t)) := by
    rw [sum_three, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [sxQ_point, sp i (mem_range.mp hi)]
    refine congrArg (· - _) ?_
    rw [mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [show (3 * i + k) / 3 = i by have := mem_range.mp hk; omega]; ring
  have hl : sxL b (Cell.yc (Y - X)) = ∑ r ∈ range 75, (sxB b r : ℝ) * Cell.yc (Y - X) r +
      ∑ i ∈ range 25, ∑ t ∈ range 6, (sxM b i t : ℝ) * (Cell.yc (Y - X) (3 * i + rA t) * Cell.yc (Y - X) (3 * i + cB t)) := mz_split _ fun s => (dec 60 32 b s : ℝ)
  -- the rounded centre
  have ce : ∑ r ∈ range 75, (-(2 * (sxN s.nu (r / 3) : ℝ) * (Cell.yc X r - (Cell.kz c r : ℝ) / 2 ^ 20))) ^ 2 ≤ (2 * (s.N : ℝ) / 2 ^ 16) ^ 2 := by
    have k : ∀ r ∈ range 75, (-(2 * (sxN s.nu (r / 3) : ℝ) * (Cell.yc X r - (Cell.kz c r : ℝ) / 2 ^ 20))) ^ 2 ≤ (2 * (s.N : ℝ)) ^ 2 * (Cell.yc X r - (Cell.kz c r : ℝ) / 2 ^ 20) ^ 2 := fun r hr => by
      have z : |(sxN s.nu (r / 3) : ℝ)| ≤ s.N := by exact_mod_cast nN (r / 3) (by have := mem_range.mp hr; omega)
      have z2 : (sxN s.nu (r / 3) : ℝ) ^ 2 ≤ (s.N : ℝ) ^ 2 := sq_le_sq' (abs_le.mp z).1 (abs_le.mp z).2
      have := mul_le_mul_of_nonneg_right z2 (sq_nonneg (2 * (Cell.yc X r - (Cell.kz c r : ℝ) / 2 ^ 20)))
      calc _ = (sxN s.nu (r / 3) : ℝ) ^ 2 * (2 * (Cell.yc X r - (Cell.kz c r : ℝ) / 2 ^ 20)) ^ 2 := by ring
        _ ≤ _ := this
        _ = _ := by ring
    refine (sum_le_sum k).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left cen (by positivity)).trans (le_of_eq (by ring))
  have g := (abs_le.mp (cs (by positivity) (by positivity) ce hR)).2
  have e2 : ∑ r ∈ range 75, -(2 * (sxN s.nu (r / 3) : ℝ) * (Cell.yc X r - (Cell.kz c r : ℝ) / 2 ^ 20)) * Cell.yc (Y - X) r =
      -2 * ∑ r ∈ range 75, (sxN s.nu (r / 3) : ℝ) * Cell.yc X r * Cell.yc (Y - X) r + 2 / 2 ^ 20 * ∑ r ∈ range 75, (sxN s.nu (r / 3) : ℝ) * (Cell.kz c r : ℝ) * Cell.yc (Y - X) r := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun r _ => by ring
  rw [e] at f
  rw [e2] at g
  rw [hq, hl]
  generalize ∑ r ∈ range 75, (sxB b r : ℝ) * Cell.yc (Y - X) r = B at *
  generalize ∑ i ∈ range 25, ∑ t ∈ range 6, (sxM b i t : ℝ) * (Cell.yc (Y - X) (3 * i + rA t) * Cell.yc (Y - X) (3 * i + cB t)) = M at *
  generalize ∑ r ∈ range 75, (pqL L r : ℝ) * Cell.yc (Y - X) r = A at *
  generalize ∑ r ∈ range 75, (sxN s.nu (r / 3) : ℝ) * Cell.yc X r * Cell.yc (Y - X) r = V at *
  generalize ∑ r ∈ range 75, (sxN s.nu (r / 3) : ℝ) * (Cell.kz c r : ℝ) * Cell.yc (Y - X) r = W at *
  generalize (L.map (pqV (Cell.yc (Y - X)))).sum = S at *
  generalize ((pqH L : ℕ) : ℝ) = H at *
  have z : 0 ≤ (B + M + s.g) ^ 2 := sq_nonneg _
  have t1 : (s.w : ℝ) * ((R : ℝ) / 2 ^ 20) = 2 ^ 20 * ((s.w * R) / 2 ^ 40) := by ring
  have t2 : 2 * (s.N : ℝ) / 2 ^ 16 * ((R : ℝ) / 2 ^ 20) = 32 * (s.N * R) / 2 ^ 40 := by ring
  rw [t1] at f; rw [t2] at g
  have h3 : 4 * H + s.g * s.g + (s.w * R / 2 ^ 40 + 32 * (s.N * R) / 2 ^ 40) ≤ s.H := by
    have : (1099511627776 : ℝ) = 2 ^ 40 := by norm_num
    rw [this] at h2
    have := div_le_div_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 ^ 40)
    have e : (2 ^ 40 * (4 * H + s.g * s.g) + (s.w * R + 32 * (s.N * R))) / 2 ^ 40 = 4 * H + s.g * s.g + (s.w * R / 2 ^ 40 + 32 * (s.N * R) / 2 ^ 40) := by ring
    rw [e, mul_div_cancel_left₀ _ (by positivity)] at this
    exact this
  have f' : 2 * s.g * B - 4 * A - 2 / 2 ^ 20 * W ≤ s.w * R / 2 ^ 40 := by
    have := div_le_div_of_nonneg_right f (by positivity : (0 : ℝ) ≤ 2 ^ 20)
    rw [mul_div_cancel_left₀ _ (by positivity)] at this
    refine le_trans (le_of_eq ?_) this
    ring
  nlinarith
/-- **The additional polynomial is bounded on the shell** for a configuration with the least power. -/
theorem linXS_sound {E : Xs} {l : Lin} {P : List Pa} {Q : List Pq} {x : Sx} (h : linXS E c q l P Q x = true) (hX : ∀ i, ‖X i‖ = 1) (hY : ∀ i, ‖Y i‖ = 1) (cen : ∑ r ∈ range 75, (Cell.yc X r - (Cell.kz c r : ℝ) / 2 ^ 20) ^ 2 ≤ (1 / 2 ^ 16) ^ 2)
    (hI : ∀ p ∈ l.I, Cell.Pwr c q p.C p.Q Y) (hW : ∀ p ∈ l.W, (∀ k ∈ p.L, Cell.Pwr c q k.C k.Q Y) ∧ ∀ k ∈ p.L', Cell.Pwr c q k.C k.Q Y)
    (hP : ∀ p ∈ P, (∀ k ∈ p.L, Cell.Pwr c q k.C k.Q Y) ∧ ∀ k ∈ p.L', Cell.Pwr c q k.C k.Q Y)
    (hQ : ∀ p ∈ Q, (∀ k ∈ p.L, Cell.Pwr c q k.C k.Q Y) ∧ ∀ k ∈ p.L', Cell.Pwr c q k.C k.Q Y)
    (h1 : (l.a : ℝ) / 2 ^ 20 ≤ mass (Y - X)) (h2 : mass (Y - X) ≤ (l.b : ℝ) / 2 ^ 20) :
    extraS E (Y - X) ≤ ((wiH l.W : ℕ) : ℝ) / 2 ^ 40 + ((paH P : ℕ) : ℝ) / 2 ^ 40 + (x.H : ℝ) / 2 ^ 40 - (l.T : ℝ) * l.a * l.b / 2 ^ 60 := by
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
  have r2d := sxE_rep y (sxT_num k3d.2).2
  have r3 := Rep.smul (l.a : ℤ) (K := 2 ^ 20) (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast hab.trans hb) (diaF_rep y (w := 2 ^ 23) fM fun p _ t _ => fd_le p.2 t)
  have r4 := Rep.smul (-((l.T * (l.a + l.b) : ℕ) : ℤ)) (K := 2 ^ 45) (by
    rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]
    have : l.T * (l.a + l.b) ≤ 2 ^ 24 * 2 ^ 21 := Nat.mul_le_mul hT (by omega)
    exact_mod_cast this) (oneE_rep y)
  have bE : 256 * itC l.I + 5 * l.W.length * 2 ^ 46 + 10 * P.length * 2 ^ 46 + (10 * Q.length * 2 ^ 46 + 25 * (6 * 281474976710656)) + 2 ^ 20 * (l.M.length * (6 * 2 ^ 23)) + 2 ^ 45 * (75 * 1) < 2 ^ 59 := by
    generalize itC l.I = A at cnt ⊢
    generalize l.W.length = B at cnt ⊢
    generalize P.length = B2 at cnt ⊢
    generalize Q.length = B3 at cnt ⊢
    generalize l.M.length = C at cnt ⊢
    have hC : 0 ≤ C := Nat.zero_le C
    norm_num at cnt ⊢; linarith
  have rE := (((((r1.add r2).add r2b).add (r2c.add r2d)).add r3).add r4).read (E := E.e) bE (by
    have : ((E.e : ℕ) : ℤ) = 256 * itE c l.I + wiE l.W + paE P + (pqE Q + sxE x E.b) + (l.a : ℤ) * diaF l.M - ((l.T * (l.a + l.b) : ℕ) : ℤ) * oneE + pw 59 * ((CAP.ones 60 16875 : ℕ) : ℤ) := eE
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
  have p2c := sx_all cen hX hY (R := l.R) (b := E.b) (by
    rw [m0]; refine h2.trans ?_
    push_cast at hR
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num at hR ⊢; linarith) hQ k3d.1 k3d.2
  have p3 := qs_nonneg y k4.1
  rw [extraS_eq, extra_eq, rE, rK, m0]
  change (l.W.map fun p => (∑ r ∈ range 75, (lz p.v r : ℝ) * y r) ^ 2).sum ≤ _ at p2
  generalize (l.I.map fun p => (∑ r ∈ range 75, ((2 * (lz p.C r - lz c r) : ℤ) : ℝ) * y r - p.k) * qs y p.n).sum = S1 at *
  change (P.map (paV y)).sum ≤ _ at p2b
  generalize (P.map (paV y)).sum = S3 at *
  generalize ((paH P : ℕ) : ℝ) = H2 at *
  change (Q.map (pqV y)).sum + ∑ i ∈ range 25, ∑ t ∈ range 6, (sxQ x E.b i t : ℝ) * (y (3 * i + rA t) * y (3 * i + cB t)) - sxL E.b y ^ 2 ≤ _ at p2c
  generalize (Q.map (pqV y)).sum = S4 at *
  generalize ∑ i ∈ range 25, ∑ t ∈ range 6, (sxQ x E.b i t : ℝ) * (y (3 * i + rA t) * y (3 * i + cB t)) = S5 at *
  change _ - sxL E.b y ^ 2 / 2 ^ 40 ≤ _
  generalize sxL E.b y ^ 2 = S6 at *
  generalize (x.H : ℝ) = H3 at *
  generalize (l.W.map fun p => (∑ r ∈ range 75, (lz p.v r : ℝ) * y r) ^ 2).sum = S2 at *
  generalize qs y l.M = M at *
  generalize mass (Y - X) = μ at *
  generalize ((wiH l.W : ℕ) : ℝ) = H at *
  have q1 : 0 ≤ (μ - (l.a : ℝ) / 2 ^ 20) * M := mul_nonneg (by linarith) p3
  have q2 : 0 ≤ (l.T : ℝ) * ((μ - (l.a : ℝ) / 2 ^ 20) * ((l.b : ℝ) / 2 ^ 20 - μ)) := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (by linarith))
  have id : (((256 : ℤ) : ℝ) * S1 + S2 + S3 + (S4 + S5) + ((l.a : ℤ) : ℝ) * M + ((-((l.T * (l.a + l.b) : ℕ) : ℤ) : ℤ) : ℝ) * μ) / 2 ^ 40 + μ * (((l.T : ℤ) : ℝ) * μ + (((-1 : ℤ)) : ℝ) * M) / 2 ^ 20 =
      S1 / 2 ^ 32 + S2 / 2 ^ 40 + S3 / 2 ^ 40 + (S4 + S5) / 2 ^ 40 - ((μ - (l.a : ℝ) / 2 ^ 20) * M) / 2 ^ 20 - ((l.T : ℝ) * ((μ - (l.a : ℝ) / 2 ^ 20) * ((l.b : ℝ) / 2 ^ 20 - μ))) / 2 ^ 20 -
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
#print axioms T25.Start.linXS_sound
