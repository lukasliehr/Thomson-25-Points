import T25.CpLinK
import T25.CnLin
import T25.CpP

/-! The additional polynomial of a comparison on a shell is bounded by the inequalities of the shell and of the nearest table. -/

namespace T25.Start
open Finset T25.Ref T25.Ref.Cert
open scoped RealInnerProductSpace

/-! ### Numbers with 75 rows of 225 signed digits -/

/-- `z` has digits bounded by `b`, and the bilinear form of the digits at `y`, `m` is `v`. -/
def Rep (y m : ℕ → ℝ) (z : ℤ) (b : ℕ) (v : ℝ) : Prop := ∃ c : ℕ → ℕ → ℤ, z = ∑ r ∈ range 75, ∑ s ∈ range 225, c r s * 2 ^ (60 * (225 * r + s)) ∧
  (∀ r s, |c r s| ≤ b) ∧ ∑ r ∈ range 75, ∑ s ∈ range 225, (c r s : ℝ) * (y r * m s) = v
/-- The same for one row. -/
def Row (m : ℕ → ℝ) (z : ℤ) (b : ℕ) (v : ℝ) : Prop := ∃ c : ℕ → ℤ, z = ∑ s ∈ range 225, c s * 2 ^ (60 * s) ∧
  (∀ s, |c s| ≤ b) ∧ ∑ s ∈ range 225, (c s : ℝ) * m s = v

variable {y m : ℕ → ℝ} {z z' : ℤ} {b b' : ℕ} {v v' : ℝ}

theorem Rep.zero : Rep y m 0 0 0 := ⟨fun _ _ => 0, by simp, by simp, by simp⟩
theorem Row.zero : Row m 0 0 0 := ⟨fun _ => 0, by simp, by simp, by simp⟩
theorem Rep.add (h : Rep y m z b v) (k : Rep y m z' b' v') : Rep y m (z + z') (b + b') (v + v') := by
  obtain ⟨c, h1, h2, h3⟩ := h
  obtain ⟨d, k1, k2, k3⟩ := k
  refine ⟨fun r s => c r s + d r s, ?_, fun r s => ?_, ?_⟩
  · rw [h1, k1, ← sum_add_distrib]; refine sum_congr rfl fun r _ => ?_
    rw [← sum_add_distrib]; exact sum_congr rfl fun s _ => by ring
  · push_cast; exact (abs_add_le _ _).trans (add_le_add (h2 r s) (k2 r s))
  · rw [← h3, ← k3, ← sum_add_distrib]; refine sum_congr rfl fun r _ => ?_
    rw [← sum_add_distrib]; exact sum_congr rfl fun s _ => by push_cast; ring
theorem Row.add (h : Row m z b v) (k : Row m z' b' v') : Row m (z + z') (b + b') (v + v') := by
  obtain ⟨c, h1, h2, h3⟩ := h
  obtain ⟨d, k1, k2, k3⟩ := k
  refine ⟨fun s => c s + d s, ?_, fun s => ?_, ?_⟩
  · rw [h1, k1, ← sum_add_distrib]; exact sum_congr rfl fun s _ => by ring
  · push_cast; exact (abs_add_le _ _).trans (add_le_add (h2 s) (k2 s))
  · rw [← h3, ← k3, ← sum_add_distrib]; exact sum_congr rfl fun s _ => by push_cast; ring
theorem Rep.smul (k : ℤ) {K : ℕ} (hk : |k| ≤ K) (h : Rep y m z b v) : Rep y m (k * z) (K * b) (k * v) := by
  obtain ⟨c, h1, h2, h3⟩ := h
  refine ⟨fun r s => k * c r s, ?_, fun r s => ?_, ?_⟩
  · rw [h1, mul_sum]; refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
  · rw [abs_mul]; push_cast; exact mul_le_mul hk (h2 r s) (abs_nonneg _) (by positivity)
  · rw [← h3, mul_sum]; refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun s _ => by push_cast; ring
theorem Row.smul (k : ℤ) {K : ℕ} (hk : |k| ≤ K) (h : Row m z b v) : Row m (k * z) (K * b) (k * v) := by
  obtain ⟨c, h1, h2, h3⟩ := h
  refine ⟨fun s => k * c s, ?_, fun s => ?_, ?_⟩
  · rw [h1, mul_sum]; exact sum_congr rfl fun s _ => by ring
  · rw [abs_mul]; push_cast; exact mul_le_mul hk (h2 s) (abs_nonneg _) (by positivity)
  · rw [← h3, mul_sum]; exact sum_congr rfl fun s _ => by push_cast; ring
theorem Rep.mono (h : Rep y m z b v) (l : b ≤ b') : Rep y m z b' v := by
  obtain ⟨c, h1, h2, h3⟩ := h
  exact ⟨c, h1, fun r s => (h2 r s).trans (by exact_mod_cast l), h3⟩
theorem Row.mono (h : Row m z b v) (l : b ≤ b') : Row m z b' v := by
  obtain ⟨c, h1, h2, h3⟩ := h
  exact ⟨c, h1, fun s => (h2 s).trans (by exact_mod_cast l), h3⟩
theorem Row.single {k : ℕ} (hk : k < 225) (x : ℤ) (hx : |x| ≤ b) : Row m (x * 2 ^ (60 * k)) b (x * m k) := by
  refine ⟨fun s => if s = k then x else 0, ?_, fun s => ?_, ?_⟩
  · simp only [ite_mul, zero_mul]; rw [sum_ite_eq' (range 225) k, if_pos (mem_range.mpr hk)]
  · dsimp only; split_ifs
    · exact hx
    · simp
  · have : ∀ s ∈ range 225, ((if s = k then x else 0 : ℤ) : ℝ) * m s = if s = k then x * m s else 0 := fun s _ => by split_ifs <;> simp
    rw [sum_congr rfl this, sum_ite_eq' (range 225) k, if_pos (mem_range.mpr hk)]
/-- A column times a row. -/
theorem Rep.outer {α : ℕ → ℤ} {a : ℕ} (hα : ∀ r, |α r| ≤ a) (h : Row m z b v) :
    Rep y m ((∑ r ∈ range 75, α r * 2 ^ (60 * (225 * r))) * z) (a * b) ((∑ r ∈ range 75, (α r : ℝ) * y r) * v) := by
  obtain ⟨c, h1, h2, h3⟩ := h
  refine ⟨fun r s => α r * c s, ?_, fun r s => ?_, ?_⟩
  · rw [h1, sum_mul_sum]; refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
    rw [mul_add, pow_add]; ring
  · rw [abs_mul]; push_cast; exact mul_le_mul (hα r) (h2 s) (abs_nonneg _) (by positivity)
  · rw [← h3, sum_mul_sum]; exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by push_cast; ring
theorem Rep.single {k l : ℕ} (hk : k < 75) (hl : l < 225) (x : ℤ) (hx : |x| ≤ b) : Rep y m (x * 2 ^ (60 * (225 * k + l))) b (x * (y k * m l)) := by
  have := Rep.outer (y := y) (α := fun r => if r = k then 1 else 0) (a := 1) (fun r => by split_ifs <;> simp) (Row.single (m := m) hl x hx)
  have e1 : ∑ r ∈ range 75, (if r = k then 1 else 0 : ℤ) * 2 ^ (60 * (225 * r)) = 2 ^ (60 * (225 * k)) := by
    simp only [ite_mul, zero_mul, one_mul]; rw [sum_ite_eq' (range 75) k, if_pos (mem_range.mpr hk)]
  have e2 : ∑ r ∈ range 75, ((if r = k then 1 else 0 : ℤ) : ℝ) * y r = y k := by
    have : ∀ s ∈ range 75, ((if s = k then 1 else 0 : ℤ) : ℝ) * y s = if s = k then y s else 0 := fun s _ => by split_ifs <;> simp
    rw [sum_congr rfl this, sum_ite_eq' (range 75) k, if_pos (mem_range.mpr hk)]
  rw [e1, e2, one_mul] at this
  have e3 : x * 2 ^ (60 * (225 * k + l)) = 2 ^ (60 * (225 * k)) * (x * 2 ^ (60 * l)) := by rw [mul_add, pow_add]; ring
  have e4 : (x : ℝ) * (y k * m l) = y k * (x * m l) := by ring
  rw [e3, e4]; exact this
theorem Rep.smZ {f : ℕ → ℤ} {g : ℕ → ℝ} {n : ℕ} (h : ∀ t < n, Rep y m (f t) b (g t)) : Rep y m (smZ f n) (n * b) (∑ t ∈ range n, g t) := by
  induction n with
  | zero => rw [Nat.zero_mul, sum_range_zero]; exact Rep.zero
  | succ n ih =>
    have := (ih fun t ht => h t (by omega)).add (h n (by omega))
    rw [sum_range_succ, Nat.succ_mul]; exact this
theorem Row.smZ {f : ℕ → ℤ} {g : ℕ → ℝ} {n : ℕ} (h : ∀ t < n, Row m (f t) b (g t)) : Row m (smZ f n) (n * b) (∑ t ∈ range n, g t) := by
  induction n with
  | zero => rw [Nat.zero_mul, sum_range_zero]; exact Row.zero
  | succ n ih =>
    have := (ih fun t ht => h t (by omega)).add (h n (by omega))
    rw [sum_range_succ, Nat.succ_mul]; exact this

theorem sum_two (f : ℕ → ℤ) (n : ℕ) : ∑ k ∈ range (225 * n), f k = ∑ r ∈ range n, ∑ s ∈ range 225, f (225 * r + s) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ (fun r => ∑ s ∈ range 225, f (225 * r + s)) n]

/-- The digits of a number with an offset. -/
theorem dec_rep {a N : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 60) {Z : ℕ} {c : ℕ → ℤ} (hZ : (Z : ℤ) = ∑ k ∈ range N, c k * 2 ^ (60 * k) + pw (a - 1) * (CAP.ones 60 N : ℕ))
    (hc : ∀ k < N, |c k| < 2 ^ (a - 1)) {k : ℕ} (hk : k < N) : dec 60 a Z k = c k := by
  have p : (2 : ℤ) ^ a = 2 * 2 ^ (a - 1) := by exact_mod_cast CAP.two_pow_pred ha
  have ex : ∀ k, ∃ x : ℕ, k < N → (x : ℤ) = c k + 2 ^ (a - 1) ∧ x < 2 ^ a := fun k => by
    by_cases h : k < N
    · have := abs_lt.mp (hc k h)
      refine ⟨(c k + 2 ^ (a - 1)).toNat, fun _ => ?_⟩
      have e : ((c k + 2 ^ (a - 1)).toNat : ℤ) = c k + 2 ^ (a - 1) := Int.toNat_of_nonneg (by linarith)
      refine ⟨e, ?_⟩
      have : (((c k + 2 ^ (a - 1)).toNat : ℕ) : ℤ) < ((2 ^ a : ℕ) : ℤ) := by rw [e]; push_cast; linarith
      exact_mod_cast this
    · exact ⟨0, fun h' => absurd h' h⟩
  choose x hx using ex
  have l : (2 : ℕ) ^ a ≤ 2 ^ 60 := Nat.pow_le_pow_right two_pos ha'
  have e : Z = CAP.packSum 60 N x := by
    have : (Z : ℤ) = (CAP.packSum 60 N x : ℕ) := by
      rw [hZ, CAP.ones_eq 60 N (by norm_num), CAP.packSum, CAP.packSum, pw_cast]
      push_cast
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k hk => ?_
      rw [(hx k (mem_range.mp hk)).1]; ring
    exact_mod_cast this
  have s : CAP.slot 60 Z k = x k := by rw [e]; exact CAP.slot_packSum 60 N x (fun j hj => (hx j hj).2.trans_le l) k hk
  change ((Nat.land (CAP.slot 60 Z k) (CAP.mask a) : ℕ) : ℤ) - ((2 ^ (a - 1) : ℕ) : ℤ) = c k
  rw [s, CAP.mask_eq]
  have : Nat.land (x k) (2 ^ a - 1) = x k := (Nat.and_two_pow_sub_one_eq_mod (x k) a).trans (Nat.mod_eq_of_lt (hx k hk).2)
  rw [this, (hx k hk).1]; push_cast; ring

theorem Rep.read {E : ℕ} (h : Rep y m z b v) (hb : b < 2 ^ 59) (e : (E : ℤ) = z + pw 59 * (CAP.ones 60 16875 : ℕ)) :
    ∑ r ∈ range 75, ∑ s ∈ range 225, (dec 60 60 E (225 * r + s) : ℝ) * (y r * m s) = v := by
  obtain ⟨c, h1, h2, h3⟩ := h
  have d := fun k (hk : k < 16875) => dec_rep (a := 60) (N := 16875) (by norm_num) le_rfl (Z := E) (c := fun k => c (k / 225) (k % 225)) (by
    rw [e, h1, show 16875 = 225 * 75 from rfl, sum_two]
    refine congrArg (· + _) (sum_congr rfl fun r _ => sum_congr rfl fun s hs => ?_)
    have hs := mem_range.mp hs
    rw [show (225 * r + s) / 225 = r by omega, show (225 * r + s) % 225 = s by omega])
    (fun k _ => (h2 _ _).trans_lt (by exact_mod_cast hb)) hk
  rw [← h3]
  refine sum_congr rfl fun r hr => sum_congr rfl fun s hs => ?_
  have hs := mem_range.mp hs
  have hr := mem_range.mp hr
  rw [d _ (by omega), show (225 * r + s) / 225 = r by omega, show (225 * r + s) % 225 = s by omega]
theorem Row.read {E : ℕ} (h : Row m z b v) (hb : b < 2 ^ 47) (e : (E : ℤ) = z + pw 47 * (CAP.ones 60 225 : ℕ)) :
    ∑ s ∈ range 225, (dec 60 48 E s : ℝ) * m s = v := by
  obtain ⟨c, h1, h2, h3⟩ := h
  rw [← h3]
  refine sum_congr rfl fun s hs => ?_
  rw [dec_rep (a := 48) (N := 225) (by norm_num) (by norm_num) (by rw [e, h1]) (fun k _ => (h2 _).trans_lt (by exact_mod_cast hb)) (mem_range.mp hs)]

/-! ### The functions of the points -/

/-- The nine functions of all points. -/
noncomputable def mz (y : ℕ → ℝ) (s : ℕ) : ℝ :=
  if s % 9 < 3 then y (3 * (s / 9) + s % 9) else y (3 * (s / 9) + rA (s % 9 - 3)) * y (3 * (s / 9) + cB (s % 9 - 3))
theorem mz_lo (y : ℕ → ℝ) (i : ℕ) {t : ℕ} (ht : t < 3) : mz y (9 * i + t) = y (3 * i + t) := by
  unfold mz; rw [show (9 * i + t) % 9 = t by omega, show (9 * i + t) / 9 = i by omega, if_pos ht]
theorem mz_hi (y : ℕ → ℝ) (i : ℕ) {t : ℕ} (ht : t < 6) : mz y (9 * i + (3 + t)) = y (3 * i + rA t) * y (3 * i + cB t) := by
  unfold mz; rw [show (9 * i + (3 + t)) % 9 = 3 + t by omega, show (9 * i + (3 + t)) / 9 = i by omega, if_neg (by omega), Nat.add_sub_cancel_left]
theorem rA_val : rA 0 = 0 ∧ rA 1 = 0 ∧ rA 2 = 0 ∧ rA 3 = 1 ∧ rA 4 = 1 ∧ rA 5 = 2 := by decide +kernel
theorem cB_val : cB 0 = 0 ∧ cB 1 = 1 ∧ cB 2 = 2 ∧ cB 3 = 1 ∧ cB 4 = 2 ∧ cB 5 = 2 := by decide +kernel
theorem rA_lt {t : ℕ} (h : t < 6) : rA t < 3 := by obtain ⟨a, b, c, d, e, f⟩ := rA_val; interval_cases t <;> omega
theorem cB_lt {t : ℕ} (h : t < 6) : cB t < 3 := by obtain ⟨a, b, c, d, e, f⟩ := cB_val; interval_cases t <;> omega

/-- The form of a point, with the factor `2 ^ 20`. -/
noncomputable def qf (y : ℕ → ℝ) (p : ℕ × ℕ) : ℝ := ∑ t ∈ range 6, (fd p.2 t : ℝ) * (y (3 * p.1 + rA t) * y (3 * p.1 + cB t))
noncomputable def qs (y : ℕ → ℝ) (l : List (ℕ × ℕ)) : ℝ := (l.map (qf y)).sum

theorem qf_nonneg (y : ℕ → ℝ) (p : ℕ × ℕ) (h : psd3 p.2 = true) : 0 ≤ qf y p := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := rA_val
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := cB_val
  have h1 := bt h
  have h2 := bt h1.2
  have ha := of_decide_eq_true h1.1
  have hb := of_decide_eq_true h2.1
  have hc := of_decide_eq_true h2.2
  unfold qf
  simp only [sum_range_succ, sum_range_zero, zero_add, a0, a1, a2, a3, a4, a5, b0, b1, b2, b3, b4, b5]
  generalize fd p.2 0 = a at *
  generalize fd p.2 1 = b at *
  generalize fd p.2 2 = c at *
  generalize fd p.2 3 = d at *
  generalize fd p.2 4 = e at *
  generalize fd p.2 5 = f at *
  have hb : 0 < 4 * (a * d) - b * b := hb
  have hc : 0 ≤ 4 * (a * (d * f)) + b * (c * e) - a * (e * e) - d * (c * c) - f * (b * b) := hc
  have ha : (0 : ℝ) < a := by exact_mod_cast ha
  have hb : (0 : ℝ) < 4 * (a * d) - b * b := by exact_mod_cast hb
  have hc : (0 : ℝ) ≤ 4 * (a * (d * f)) + b * (c * e) - a * (e * e) - d * (c * c) - f * (b * b) := by exact_mod_cast hc
  generalize y (3 * p.1 + 0) = u
  generalize y (3 * p.1 + 1) = v
  generalize y (3 * p.1 + 2) = w
  generalize (a : ℝ) = a at *
  generalize (b : ℝ) = b at *
  generalize (c : ℝ) = c at *
  generalize (d : ℝ) = d at *
  generalize (e : ℝ) = e at *
  generalize (f : ℝ) = f at *
  have id : 4 * a * (4 * (a * d) - b * b) * (a * (u * u) + b * (u * v) + c * (u * w) + d * (v * v) + e * (v * w) + f * (w * w)) =
      (4 * (a * d) - b * b) * (2 * a * u + b * v + c * w) ^ 2 + ((4 * (a * d) - b * b) * v + (2 * a * e - b * c) * w) ^ 2 +
        4 * a * (4 * (a * (d * f)) + b * (c * e) - a * (e * e) - d * (c * c) - f * (b * b)) * w ^ 2 := by ring
  have p1 : 0 < 4 * a * (4 * (a * d) - b * b) := by positivity
  refine nonneg_of_mul_nonneg_right (a := 4 * a * (4 * (a * d) - b * b)) ?_ p1
  rw [id]; positivity

theorem formOk_all {l : List (ℕ × ℕ)} (h : formOk l = true) : ∀ p ∈ l, p.1 < 25 ∧ psd3 p.2 = true := by
  induction l with
  | nil => intro p hp; exact absurd hp List.not_mem_nil
  | cons p l ih =>
    have a := bt h
    have b := bt a.1
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨Nat.blt_eq.mp b.1, b.2⟩
    · exact ih a.2 q hq
theorem qs_nonneg (y : ℕ → ℝ) {l : List (ℕ × ℕ)} (h : formOk l = true) : 0 ≤ qs y l :=
  List.sum_nonneg fun x hx => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact qf_nonneg y p (formOk_all h p hp).2

theorem fd_le (n t : ℕ) : |fd n t| ≤ (2 ^ 23 : ℕ) := (dec_le (by norm_num)).trans (by norm_num)
theorem lz_le (C r : ℕ) : |lz C r| ≤ (2 ^ 21 : ℕ) := by
  have := CAP.slot_lt 22 C r
  change |((CAP.slot 22 C r : ℕ) : ℤ) - 2097152| ≤ _
  rw [abs_le]; constructor <;> push_cast <;> omega

theorem rowF_rep (y : ℕ → ℝ) {w : ℕ} {l : List (ℕ × ℕ)} (h : ∀ p ∈ l, p.1 < 25) (hw : ∀ p ∈ l, ∀ t < 6, |fd p.2 t| ≤ (w : ℤ)) :
    Row (mz y) (rowF l) (l.length * (6 * w)) (qs y l) := by
  induction l with
  | nil => rw [List.length_nil, Nat.zero_mul]; exact Row.zero
  | cons p l ih =>
    have hp := h p List.mem_cons_self
    have a := Row.smZ (m := mz y) (n := 6) (b := w) (f := fun t => Int.mul (fd p.2 t) (pw (Nat.mul 60 (Nat.add (Nat.mul 9 p.1) (Nat.add 3 t)))))
      (g := fun t => (fd p.2 t : ℝ) * (y (3 * p.1 + rA t) * y (3 * p.1 + cB t))) fun t ht => by
        have := Row.single (m := mz y) (k := 9 * p.1 + (3 + t)) (by omega) (fd p.2 t) (hw p List.mem_cons_self t ht)
        rw [mz_hi y p.1 ht] at this
        rw [pw_cast]; exact this
    have := a.add (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) fun q hq => hw q (List.mem_cons_of_mem _ hq))
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm, qs, List.map_cons, List.sum_cons]
    exact this
theorem diaF_rep (y : ℕ → ℝ) {w : ℕ} {l : List (ℕ × ℕ)} (h : ∀ p ∈ l, p.1 < 25) (hw : ∀ p ∈ l, ∀ t < 6, |fd p.2 t| ≤ (w : ℤ)) :
    Rep y (mz y) (diaF l) (l.length * (6 * w)) (qs y l) := by
  induction l with
  | nil => rw [List.length_nil, Nat.zero_mul]; exact Rep.zero
  | cons p l ih =>
    have hp := h p List.mem_cons_self
    have a := Rep.smZ (y := y) (m := mz y) (n := 6) (b := w)
      (f := fun t => Int.mul (fd p.2 t) (pw (Nat.mul 60 (Nat.add (Nat.mul 225 (Nat.add (Nat.mul 3 p.1) (rA t))) (Nat.add (Nat.mul 9 p.1) (cB t))))))
      (g := fun t => (fd p.2 t : ℝ) * (y (3 * p.1 + rA t) * y (3 * p.1 + cB t))) fun t ht => by
        have h1 := rA_lt ht
        have h2 := cB_lt ht
        have := Rep.single (y := y) (m := mz y) (k := 3 * p.1 + rA t) (l := 9 * p.1 + cB t) (by omega) (by omega) (fd p.2 t) (hw p List.mem_cons_self t ht)
        rw [mz_lo y p.1 h2] at this
        rw [pw_cast]; exact this
    have := a.add (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) fun q hq => hw q (List.mem_cons_of_mem _ hq))
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm, qs, List.map_cons, List.sum_cons]
    exact this

theorem colV_eq (f : ℕ → ℤ) : colV f = ∑ r ∈ range 75, f r * 2 ^ (60 * (225 * r)) := by
  rw [colV, smZ_eq]; exact sum_congr rfl fun r _ => by rw [pw_cast]; rfl
theorem rowV_rep (y : ℕ → ℝ) (f : ℕ → ℤ) (hf : ∀ r, |f r| ≤ b) : Row (mz y) (rowV f) (75 * b) (∑ r ∈ range 75, (f r : ℝ) * y r) :=
  Row.smZ fun r hr => by
    have := Row.single (m := mz y) (k := 9 * (r / 3) + r % 3) (by omega) (f r) (hf r)
    rw [mz_lo y (r / 3) (by omega), show 3 * (r / 3) + r % 3 = r by omega] at this
    rw [pw_cast]; exact this
theorem oneE_rep (y : ℕ → ℝ) : Rep y (mz y) oneE (75 * 1) (∑ r ∈ range 75, y r ^ 2) :=
  Rep.smZ fun r hr => by
    have := Rep.single (y := y) (m := mz y) (b := 1) (k := r) (l := 9 * (r / 3) + r % 3) hr (by omega) 1 (by simp)
    rw [mz_lo y (r / 3) (by omega), show 3 * (r / 3) + r % 3 = r by omega, one_mul, Int.cast_one, one_mul, ← sq] at this
    rw [pw_cast]; exact this
theorem oneF_rep (y : ℕ → ℝ) : Row (mz y) oneF (75 * 1) (∑ r ∈ range 75, y r ^ 2) :=
  Row.smZ fun r hr => by
    have k : ∀ u < 3, CAP.slot 3 344 u < 6 ∧ rA (CAP.slot 3 344 u) = u ∧ cB (CAP.slot 3 344 u) = u := by decide +kernel
    obtain ⟨k1, k2, k3⟩ := k (r % 3) (by omega)
    have := Row.single (m := mz y) (b := 1) (k := 9 * (r / 3) + (3 + CAP.slot 3 344 (r % 3))) (by omega) 1 (by simp)
    rw [mz_hi y (r / 3) k1, k2, k3, show 3 * (r / 3) + r % 3 = r by omega, one_mul, Int.cast_one, one_mul, ← sq] at this
    rw [pw_cast]; exact this

/-! ### The additional polynomial in coordinates -/

theorem sum_nine (F : ℕ → ℝ) : ∑ s ∈ range 225, F s = ∑ j : Fin 25, ∑ t ∈ range 9, F (9 * j + t) := by
  have k : ∀ n, ∑ s ∈ range (9 * n), F s = ∑ j ∈ range n, ∑ t ∈ range 9, F (9 * j + t) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ (fun j => ∑ t ∈ range 9, F (9 * j + t)) n]
  have := k 25
  rw [show 9 * 25 = 225 from rfl] at this
  rw [this, sum_range]

theorem dots_mz (w a z : ℕ) (d : Config) (j : Fin 25) (i : ℕ) :
    dots (ringAr ℝ) w a z (m9 (Cert.v3 (d j))) i = ∑ t ∈ range 9, (dec w a z (i + t) : ℝ) * mz (Cell.yc d) (9 * j + t) := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := rA_val
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := cB_val
  have y0 : Cell.yc d (3 * j + 0) = d j 0 := yc_at d j 0
  have y1 : Cell.yc d (3 * j + 1) = d j 1 := yc_at d j 1
  have y2 : Cell.yc d (3 * j + 2) = d j 2 := yc_at d j 2
  have l0 := mz_lo (Cell.yc d) j (t := 0) (by norm_num)
  have l1 := mz_lo (Cell.yc d) j (t := 1) (by norm_num)
  have l2 := mz_lo (Cell.yc d) j (t := 2) (by norm_num)
  have h0 := mz_hi (Cell.yc d) j (t := 0) (by norm_num)
  have h1 := mz_hi (Cell.yc d) j (t := 1) (by norm_num)
  have h2 := mz_hi (Cell.yc d) j (t := 2) (by norm_num)
  have h3 := mz_hi (Cell.yc d) j (t := 3) (by norm_num)
  have h4 := mz_hi (Cell.yc d) j (t := 4) (by norm_num)
  have h5 := mz_hi (Cell.yc d) j (t := 5) (by norm_num)
  simp only [a0, a1, a2, a3, a4, a5, b0, b1, b2, b3, b4, b5, y0, y1, y2, Nat.reduceAdd] at l0 l1 l2 h0 h1 h2 h3 h4 h5
  simp only [sum_range_succ, sum_range_zero, zero_add, l0, l1, l2, h0, h1, h2, h3, h4, h5]
  simp only [m9, dots_cons, dots_nil, ar_add, ar_mul, ar_int, Cert.v3, add_assoc, Nat.reduceAdd, add_zero]

theorem dec_row (E : Xt) (i : ℕ) {s : ℕ} (hs : s < 675) : dec 60 60 (xRow E i) s = dec 60 60 E.e (675 * i + s) := by
  have : CAP.slot 60 (xRow E i) s = CAP.slot 60 E.e (675 * i + s) := by
    unfold xRow
    rw [CAP.slot_eq 40500, show 40500 * i = 60 * (675 * i) by ring, show 40500 = 60 * 675 from rfl, CAP.slot_mod _ _ _ _ hs, CAP.slot_div]
  unfold dec; rw [this]

theorem extra_eq (E : Xt) (d : Config) : extra E d =
    (∑ r ∈ range 75, ∑ s ∈ range 225, (dec 60 60 E.e (225 * r + s) : ℝ) * (Cell.yc d r * mz (Cell.yc d) s)) / 2 ^ 40 +
      mass d * (∑ s ∈ range 225, (dec 60 48 E.k s : ℝ) * mz (Cell.yc d) s) / 2 ^ 20 := by
  have a : ∀ i j : Fin 25, xpP (ringAr ℝ) (xRow E i) E.k i j (Cert.v3 (d i)) (Cert.v3 (d j)) =
      2 ^ 131 * (∑ a : Fin 3, ∑ t ∈ range 9, (dec 60 60 E.e (225 * (3 * i + a) + (9 * j + t)) : ℝ) * (Cell.yc d (3 * i + a) * mz (Cell.yc d) (9 * j + t))) +
        2 ^ 151 * (‖d j‖ ^ 2 * ∑ t ∈ range 9, (dec 60 48 E.k (9 * i + t) : ℝ) * mz (Cell.yc d) (9 * i + t)) := fun i j => by
    have hj := j.isLt
    have r : ∀ a < 3, dots (ringAr ℝ) 60 60 (xRow E i) (m9 (Cert.v3 (d j))) (225 * a + 9 * j) =
        ∑ t ∈ range 9, (dec 60 60 E.e (225 * (3 * i + a) + (9 * j + t)) : ℝ) * mz (Cell.yc d) (9 * j + t) := fun a ha => by
      rw [dots_mz]
      refine sum_congr rfl fun t ht => ?_
      have ht := mem_range.mp ht
      rw [dec_row E i (by omega), show 675 * (i : ℕ) + (225 * a + 9 * j + t) = 225 * (3 * i + a) + (9 * j + t) by ring]
    have r0 := r 0 (by norm_num)
    have r1 := r 1 (by norm_num)
    have r2 := r 2 (by norm_num)
    rw [Nat.mul_zero, zero_add] at r0
    rw [Nat.mul_one] at r1
    rw [show 225 * 2 = 450 from rfl] at r2
    have z : ∀ a : Fin 3, ∑ t ∈ range 9, (dec 60 60 E.e (225 * (3 * i + a) + (9 * j + t)) : ℝ) * (Cell.yc d (3 * i + a) * mz (Cell.yc d) (9 * j + t)) =
        Cell.yc d (3 * i + a) * ∑ t ∈ range 9, (dec 60 60 E.e (225 * (3 * i + a) + (9 * j + t)) : ℝ) * mz (Cell.yc d) (9 * j + t) := fun a => by
      rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
    have y0 : Cell.yc d (3 * i + ((0 : Fin 3) : ℕ)) = (Cert.v3 (d i)).x := yc_at d i 0
    have y1 : Cell.yc d (3 * i + ((1 : Fin 3) : ℕ)) = (Cert.v3 (d i)).y := yc_at d i 1
    have y2 : Cell.yc d (3 * i + ((2 : Fin 3) : ℕ)) = (Cert.v3 (d i)).z := yc_at d i 2
    rw [xpP_eq, r0, r1, r2, dots_mz, sq3_nn, nn_v3, Fin.sum_univ_three, pw_cast, pw_cast, z, z, z, y0, y1, y2]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    push_cast
    ring
  have b : ∑ i : Fin 25, ∑ j : Fin 25, xpP (ringAr ℝ) (xRow E i) E.k i j (Cert.v3 (d i)) (Cert.v3 (d j)) =
      2 ^ 131 * (∑ r ∈ range 75, ∑ s ∈ range 225, (dec 60 60 E.e (225 * r + s) : ℝ) * (Cell.yc d r * mz (Cell.yc d) s)) +
        2 ^ 151 * (mass d * ∑ s ∈ range 225, (dec 60 48 E.k s : ℝ) * mz (Cell.yc d) s) := by
    simp only [a, sum_add_distrib, ← mul_sum]
    refine congrArg₂ (· + ·) (congrArg _ ?_) (congrArg _ ?_)
    · rw [sum75]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_nine]
    · rw [sum_nine, mass, sum_mul_sum, sum_comm]
  rw [extra, b]
  ring

/-! ### The combination -/

variable {c q : ℕ} {Y X : Config}

theorem formLe_all {w : ℕ} {l : List (ℕ × ℕ)} (h : formLe w l = true) : ∀ p ∈ l, ∀ t < 6, |fd p.2 t| ≤ (w : ℤ) := by
  induction l with
  | nil => intro p hp; exact absurd hp List.not_mem_nil
  | cons p l ih =>
    have a := bt h
    intro q hq t ht
    rcases List.mem_cons.mp hq with rfl | hq
    · rw [Int.abs_eq_natAbs]; exact_mod_cast nb (al_sound a.1 ht)
    · exact ih a.2 q hq t ht

theorem itE_rep (y : ℕ → ℝ) (c : ℕ) : ∀ L : List It, (∀ p ∈ L, formOk p.n = true ∧ formLe p.w p.n = true ∧ ∀ r < 75, |lz p.C r - lz c r| ≤ (p.d : ℤ)) →
    Rep y (mz y) (itE c L) (itC L) ((L.map fun p => (∑ r ∈ range 75, ((2 * (lz p.C r - lz c r) : ℤ) : ℝ) * y r - p.k) * qs y p.n).sum)
  | [], _ => by change Rep y (mz y) 0 0 _; exact Rep.zero
  | p :: L, h => by
    obtain ⟨h1, h2, h3⟩ := h p List.mem_cons_self
    have f := fun x hx => (formOk_all h1 x hx).1
    have g := formLe_all h2
    have a := Rep.outer (y := y) (α := fun r => if r < 75 then 2 * (lz p.C r - lz c r) else 0) (a := 2 * p.d) (fun r => by
      split_ifs with hr
      · rw [abs_mul]; push_cast; have := h3 r hr; norm_num; linarith
      · simp) (rowF_rep y f g)
    have e1 : ∑ r ∈ range 75, (if r < 75 then 2 * (lz p.C r - lz c r) else 0) * 2 ^ (60 * (225 * r)) = ∑ r ∈ range 75, 2 * (lz p.C r - lz c r) * 2 ^ (60 * (225 * r)) :=
      sum_congr rfl fun r hr => by rw [if_pos (mem_range.mp hr)]
    have e2 : ∑ r ∈ range 75, ((if r < 75 then 2 * (lz p.C r - lz c r) else 0 : ℤ) : ℝ) * y r = ∑ r ∈ range 75, ((2 * (lz p.C r - lz c r) : ℤ) : ℝ) * y r :=
      sum_congr rfl fun r hr => by rw [if_pos (mem_range.mp hr)]
    rw [e1, e2] at a
    have b := Rep.smul (-(p.k : ℤ)) (K := p.k) (by rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]) (diaF_rep y f g)
    have t := (a.add b).add (itE_rep y c L fun q hq => h q (List.mem_cons_of_mem _ hq))
    have ez : itE c (p :: L) = (∑ r ∈ range 75, 2 * (lz p.C r - lz c r) * 2 ^ (60 * (225 * r))) * rowF p.n + -(p.k : ℤ) * diaF p.n + itE c L := by
      change Int.sub (Int.mul (colV _) (rowF p.n)) (Int.mul (Int.ofNat p.k) (diaF p.n)) + itE c L = _
      rw [colV_eq]
      change ((∑ r ∈ range 75, 2 * (lz p.C r - lz c r) * 2 ^ (60 * (225 * r))) * rowF p.n - (p.k : ℤ) * diaF p.n) + itE c L = _
      ring
    have ev : itC (p :: L) = (2 * p.d + p.k) * (p.n.length * (6 * p.w)) + itC L := rfl
    rw [ez, List.map_cons, List.sum_cons]
    have v : (∑ r ∈ range 75, ((2 * (lz p.C r - lz c r) : ℤ) : ℝ) * y r - p.k) * qs y p.n =
        (∑ r ∈ range 75, ((2 * (lz p.C r - lz c r) : ℤ) : ℝ) * y r) * qs y p.n + ((-(p.k : ℤ) : ℤ) : ℝ) * qs y p.n := by push_cast; ring
    rw [v]
    refine t.mono (le_of_eq ?_)
    rw [ev]; ring

theorem wiE_rep (y : ℕ → ℝ) : ∀ L : List Wi, Rep y (mz y) (wiE L) (5 * L.length * 2 ^ 46) ((L.map fun p => (∑ r ∈ range 75, (lz p.v r : ℝ) * y r) ^ 2).sum)
  | [] => by change Rep y (mz y) 0 (5 * 0 * 2 ^ 46) _; rw [Nat.mul_zero, Nat.zero_mul]; exact Rep.zero
  | p :: L => by
    have a := Rep.outer (y := y) (α := lz p.v) (a := 2 ^ 21) (lz_le p.v) (rowV_rep y (lz p.v) (lz_le p.v))
    have t := a.add (wiE_rep y L)
    rw [← colV_eq] at t
    rw [List.map_cons, List.sum_cons, sq]
    refine Rep.mono (z := wiE (p :: L)) t ?_
    rw [List.length_cons]; ring_nf; omega

theorem sum_nonpos' {α : Type} {L : List α} {f : α → ℝ} (h : ∀ x ∈ L, f x ≤ 0) : (L.map f).sum ≤ 0 := by
  induction L with
  | nil => simp
  | cons x L ih => rw [List.map_cons, List.sum_cons]; linarith [h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem itOk_all : ∀ {L : List It}, itOk c q L = true → ∀ p ∈ L, formOk p.n = true ∧ (formLe p.w p.n = true ∧ ∀ r < 75, |lz p.C r - lz c r| ≤ (p.d : ℤ)) ∧
    cpW c p.C + q + (16777217 + cpW c p.C / 65536) ≤ p.k * 1048576 + p.Q
  | [], _, p, hp => absurd hp List.not_mem_nil
  | x :: L, h, p, hp => by
    have a := bt h
    have b := bt a.1
    have d := bt b.2
    rcases List.mem_cons.mp hp with rfl | hp
    · refine ⟨b.1, ⟨(bt d.1).1, fun r hr => by rw [Int.abs_eq_natAbs]; exact_mod_cast nb (al_sound (bt d.1).2 hr)⟩, ?_⟩
      have := nb d.2; rw [Cert.frcN_eq] at this; exact this
    · exact itOk_all a.2 p hp

theorem it_le (cen : ∑ r ∈ range 75, (Cell.yc X r - (Cell.kz c r : ℝ) / 2 ^ 20) ^ 2 ≤ (1 / 2 ^ 16) ^ 2) {p : It} (hc : Cell.Pwr c q p.C p.Q Y)
    (h : cpW c p.C + q + (16777217 + cpW c p.C / 65536) ≤ p.k * 1048576 + p.Q) :
    ∑ r ∈ range 75, ((2 * (lz p.C r - lz c r) : ℤ) : ℝ) * Cell.yc (Y - X) r ≤ p.k := by
  have a := cp_one (l := 4096) cen hc
  have e : ∑ r ∈ range 75, ((2 * ((4096 : ℕ) : ℤ) * (Cell.kz p.C r - Cell.kz c r) : ℤ) : ℝ) / 2 ^ 32 * Cell.yc (Y - X) r =
      (∑ r ∈ range 75, ((2 * (lz p.C r - lz c r) : ℤ) : ℝ) * Cell.yc (Y - X) r) / 2 ^ 20 := by
    rw [sum_div]; refine sum_congr rfl fun r _ => ?_
    rw [lz_eq, lz_eq]; push_cast; ring
  rw [e, ← sub_div, div_le_div_iff₀ (by positivity) (by positivity)] at a
  have h : ((cpW c p.C + q + (16777217 + cpW c p.C / 65536) : ℕ) : ℝ) ≤ ((p.k * 1048576 + p.Q : ℕ) : ℝ) := Nat.cast_le.mpr h
  push_cast at a h
  generalize ((cpW c p.C / 65536 : ℕ) : ℝ) = G at *
  norm_num at a h ⊢
  linarith

theorem wiS_sound (cen : ∑ r ∈ range 75, (Cell.yc X r - (Cell.kz c r : ℝ) / 2 ^ 20) ^ 2 ≤ (1 / 2 ^ 16) ^ 2) {R v h g : ℕ} {s : ℤ} {L : List Cp}
    (hL : ∀ k ∈ L, Cell.Pwr c q k.C k.Q Y) (hR : ∑ r ∈ range 75, Cell.yc (Y - X) r ^ 2 ≤ ((R : ℝ) / 2 ^ 20) ^ 2) (H : wiS c q R s v h g L = true) :
    (s : ℝ) * ∑ r ∈ range 75, (lz v r : ℝ) * Cell.yc (Y - X) r ≤ h := by
  obtain ⟨h1, h2⟩ := bt H
  have h1 : ((ssq (fun r => Int.sub (Int.mul s (Int.mul 4096 (lz v r))) (linR c L r)) 75 : ℕ) : ℝ) ≤ (g : ℝ) ^ 2 := by rw [sq]; exact_mod_cast nb h1
  have h2 : ((cpA c q L + g * R : ℕ) : ℝ) ≤ ((h * 4294967296 + cpB L : ℕ) : ℝ) := Nat.cast_le.mpr (nb h2)
  rw [ssq_eq] at h1
  have a := cp_sum cen L hL
  have b := (abs_le.mp (cs (Nat.cast_nonneg g) (by positivity) h1 hR)).2
  have e : 4096 * ((s : ℝ) * ∑ r ∈ range 75, (lz v r : ℝ) * Cell.yc (Y - X) r) = 2 ^ 32 * ∑ r ∈ range 75, ((linR c L r : ℤ) : ℝ) / 2 ^ 32 * Cell.yc (Y - X) r +
      ∑ r ∈ range 75, ((Int.sub (Int.mul s (Int.mul 4096 (lz v r))) (linR c L r) : ℤ) : ℝ) * Cell.yc (Y - X) r := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    have : ((Int.sub (Int.mul s (Int.mul 4096 (lz v r))) (linR c L r) : ℤ) : ℝ) = s * (4096 * lz v r) - linR c L r := by
      change ((s * (4096 * lz v r) - linR c L r : ℤ) : ℝ) = _; push_cast; ring
    rw [this]; ring
  push_cast at h2
  rw [← sub_div] at a
  have a' := mul_le_mul_of_nonneg_left a (by positivity : (0 : ℝ) ≤ 2 ^ 32)
  norm_num at a' b e h2 ⊢
  linarith

theorem wiOk_all (cen : ∑ r ∈ range 75, (Cell.yc X r - (Cell.kz c r : ℝ) / 2 ^ 20) ^ 2 ≤ (1 / 2 ^ 16) ^ 2) {R : ℕ}
    (hR : ∑ r ∈ range 75, Cell.yc (Y - X) r ^ 2 ≤ ((R : ℝ) / 2 ^ 20) ^ 2) : ∀ {L : List Wi}, (∀ p ∈ L, (∀ k ∈ p.L, Cell.Pwr c q k.C k.Q Y) ∧ ∀ k ∈ p.L', Cell.Pwr c q k.C k.Q Y) →
      wiOk c q R L = true → (L.map fun p => (∑ r ∈ range 75, (lz p.v r : ℝ) * Cell.yc (Y - X) r) ^ 2).sum ≤ (wiH L : ℕ)
  | [], _, _ => by change (0 : ℝ) ≤ ((0 : ℕ) : ℝ); simp
  | p :: L, hL, h => by
    have a := bt h
    have b := bt a.1
    obtain ⟨l1, l2⟩ := hL p List.mem_cons_self
    have u := wiS_sound cen l1 hR b.1
    have w := wiS_sound cen l2 hR b.2
    have t := wiOk_all cen hR (fun k hk => hL k (List.mem_cons_of_mem _ hk)) a.2
    have e : ((wiH (p :: L) : ℕ) : ℝ) = (p.h : ℝ) ^ 2 + (wiH L : ℕ) := by
      change ((p.h * p.h + wiH L : ℕ) : ℝ) = _; push_cast; ring
    rw [List.map_cons, List.sum_cons, e]
    refine add_le_add (sq_le_sq' ?_ ?_) t
    · push_cast at w; linarith
    · push_cast at u; linarith

/-- **The additional polynomial is bounded on the shell** for a configuration with the least power. -/
theorem linX_sound {E : Xt} {l : Lin} (h : linX E c q l = true) (cen : ∑ r ∈ range 75, (Cell.yc X r - (Cell.kz c r : ℝ) / 2 ^ 20) ^ 2 ≤ (1 / 2 ^ 16) ^ 2)
    (hI : ∀ p ∈ l.I, Cell.Pwr c q p.C p.Q Y) (hW : ∀ p ∈ l.W, (∀ k ∈ p.L, Cell.Pwr c q k.C k.Q Y) ∧ ∀ k ∈ p.L', Cell.Pwr c q k.C k.Q Y)
    (h1 : (l.a : ℝ) / 2 ^ 20 ≤ mass (Y - X)) (h2 : mass (Y - X) ≤ (l.b : ℝ) / 2 ^ 20) :
    extra E (Y - X) ≤ ((wiH l.W : ℕ) : ℝ) / 2 ^ 40 - (l.T : ℝ) * l.a * l.b / 2 ^ 60 := by
  have k1 := bt h
  have k2 := bt k1.1
  have k3 := bt k2.1
  have k4 := bt k2.2
  have k5 := bt k4.2
  have k6 := bt k5.2
  have k7 := bt k6.2
  have k8 := bt k1.2
  have k9 := bt k8.2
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
  have r3 := Rep.smul (l.a : ℤ) (K := 2 ^ 20) (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast hab.trans hb) (diaF_rep y (w := 2 ^ 23) fM fun p _ t _ => fd_le p.2 t)
  have r4 := Rep.smul (-((l.T * (l.a + l.b) : ℕ) : ℤ)) (K := 2 ^ 45) (by
    rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]
    have : l.T * (l.a + l.b) ≤ 2 ^ 24 * 2 ^ 21 := Nat.mul_le_mul hT (by omega)
    exact_mod_cast this) (oneE_rep y)
  have bE : 256 * itC l.I + 5 * l.W.length * 2 ^ 46 + 2 ^ 20 * (l.M.length * (6 * 2 ^ 23)) + 2 ^ 45 * (75 * 1) < 2 ^ 59 := by
    generalize itC l.I = A at cnt ⊢
    generalize l.W.length = B at cnt ⊢
    generalize l.M.length = C at cnt ⊢
    have hC : 0 ≤ C := Nat.zero_le C
    norm_num at cnt ⊢; linarith
  have rE := (((r1.add r2).add r3).add r4).read (E := E.e) bE (by
    have : ((E.e : ℕ) : ℤ) = 256 * itE c l.I + wiE l.W + (l.a : ℤ) * diaF l.M - ((l.T * (l.a + l.b) : ℕ) : ℤ) * oneE + pw 59 * ((CAP.ones 60 16875 : ℕ) : ℤ) := eE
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
    norm_num at hR ⊢; linarith) hW k3.2
  have p3 := qs_nonneg y k4.1
  rw [extra_eq, rE, rK, m0]
  change (l.W.map fun p => (∑ r ∈ range 75, (lz p.v r : ℝ) * y r) ^ 2).sum ≤ _ at p2
  generalize (l.I.map fun p => (∑ r ∈ range 75, ((2 * (lz p.C r - lz c r) : ℤ) : ℝ) * y r - p.k) * qs y p.n).sum = S1 at *
  generalize (l.W.map fun p => (∑ r ∈ range 75, (lz p.v r : ℝ) * y r) ^ 2).sum = S2 at *
  generalize qs y l.M = M at *
  generalize mass (Y - X) = μ at *
  generalize ((wiH l.W : ℕ) : ℝ) = H at *
  have q1 : 0 ≤ (μ - (l.a : ℝ) / 2 ^ 20) * M := mul_nonneg (by linarith) p3
  have q2 : 0 ≤ (l.T : ℝ) * ((μ - (l.a : ℝ) / 2 ^ 20) * ((l.b : ℝ) / 2 ^ 20 - μ)) := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (by linarith))
  have id : (((256 : ℤ) : ℝ) * S1 + S2 + ((l.a : ℤ) : ℝ) * M + ((-((l.T * (l.a + l.b) : ℕ) : ℤ) : ℤ) : ℝ) * μ) / 2 ^ 40 + μ * (((l.T : ℤ) : ℝ) * μ + (((-1 : ℤ)) : ℝ) * M) / 2 ^ 20 =
      S1 / 2 ^ 32 + S2 / 2 ^ 40 - ((μ - (l.a : ℝ) / 2 ^ 20) * M) / 2 ^ 20 - ((l.T : ℝ) * ((μ - (l.a : ℝ) / 2 ^ 20) * ((l.b : ℝ) / 2 ^ 20 - μ))) / 2 ^ 20 -
        (l.T : ℝ) * l.a * l.b / 2 ^ 60 := by push_cast; ring
  rw [id]
  have w1 := div_nonneg q1 (by positivity : (0 : ℝ) ≤ 2 ^ 20)
  have w2 := div_nonneg q2 (by positivity : (0 : ℝ) ≤ 2 ^ 20)
  have w3 := div_le_div_of_nonneg_right p1 (by positivity : (0 : ℝ) ≤ 2 ^ 32)
  have w4 := div_le_div_of_nonneg_right p2 (by positivity : (0 : ℝ) ≤ 2 ^ 40)
  rw [zero_div] at w3
  linarith
end T25.Start
#print axioms T25.Start.linX_sound
