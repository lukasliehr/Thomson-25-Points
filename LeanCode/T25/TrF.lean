import T25.TrB

/-! # The forms of a region as packed numbers

`Rep R W s f`: the kernel object `f` is the form `s` of the region: the strip `F N` and the entries of `F` (`T25/TrK.lean`). `en_sound`: the entry of
two forms is the bias less the trace, rounded down. -/

namespace T25.Ref.Cell.Tr
open Finset CAP T25.Pd

/-- Nine lanes, `(b, a)` at the place `3 b + a`. -/
def bl (Z : ℕ) (h : ℕ → ℕ → ℕ) : ℕ :=
  h 0 0 + h 0 1 * Z + h 0 2 * Z ^ 2 + h 1 0 * Z ^ 3 + h 1 1 * Z ^ 4 + h 1 2 * Z ^ 5 + h 2 0 * Z ^ 6 + h 2 1 * Z ^ 7 + h 2 2 * Z ^ 8
/-- Blocks of nine lanes. -/
def tp (n : ℕ) (h : ℕ → ℕ → ℕ → ℕ) : ℕ := ∑ k ∈ range n, bl (2 ^ 352) (h k) * 2 ^ (3168 * k)

theorem bl_pack (h : ℕ → ℕ → ℕ) : bl (2 ^ 352) h = packSum 352 9 fun m => h (m / 3) (m % 3) := by
  simp only [packSum, pow_mul]
  generalize 2 ^ 352 = Z
  simp [sum_range_succ, bl]

theorem bl_lt {h : ℕ → ℕ → ℕ} (hh : ∀ b a, h b a < 2 ^ 352) : bl (2 ^ 352) h < 2 ^ 3168 := by
  rw [bl_pack]; exact packSum_lt 352 9 _ fun _ _ => hh _ _

theorem slot_tp {n k : ℕ} {h : ℕ → ℕ → ℕ → ℕ} (hh : ∀ k b a, h k b a < 2 ^ 352) (hk : k < n) : slot 3168 (tp n h) k = bl (2 ^ 352) (h k) :=
  slot_packSum 3168 n (fun k => bl (2 ^ 352) (h k)) (fun j _ => bl_lt (hh j)) k hk

theorem bl_add (Z : ℕ) (f g : ℕ → ℕ → ℕ) : bl Z f + bl Z g = bl Z fun b a => f b a + g b a := by unfold bl; ring
theorem tp_add (n : ℕ) (f g : ℕ → ℕ → ℕ → ℕ) : tp n f + tp n g = tp n fun k b a => f k b a + g k b a := by
  unfold tp; rw [← sum_add_distrib]; exact sum_congr rfl fun k _ => by rw [← bl_add]; ring
theorem tp_congr {n : ℕ} {f g : ℕ → ℕ → ℕ → ℕ} (h : ∀ k < n, ∀ b < 3, ∀ a < 3, f k b a = g k b a) : tp n f = tp n g := by
  refine sum_congr rfl fun k hk => ?_
  have h := h k (mem_range.mp hk)
  unfold bl
  rw [h 0 (by omega) 0 (by omega), h 0 (by omega) 1 (by omega), h 0 (by omega) 2 (by omega), h 1 (by omega) 0 (by omega), h 1 (by omega) 1 (by omega),
    h 1 (by omega) 2 (by omega), h 2 (by omega) 0 (by omega), h 2 (by omega) 1 (by omega), h 2 (by omega) 2 (by omega)]
theorem tp_sub {n : ℕ} {f g : ℕ → ℕ → ℕ → ℕ} (h : ∀ k b a, g k b a ≤ f k b a) : tp n f - tp n g = tp n fun k b a => f k b a - g k b a := by
  refine Nat.sub_eq_of_eq_add ?_
  rw [tp_add]
  exact tp_congr fun k _ b _ a _ => (Nat.sub_add_cancel (h k b a)).symm
theorem bl_zero (Z : ℕ) : bl Z (fun _ _ => 0) = 0 := by simp [bl]
theorem sum27 (f : ℕ → ℕ) : ∑ k ∈ range 27, f k = ∑ k ∈ range 25, f k + f 25 + f 26 :=
  (sum_range_succ f 26).trans (congrArg (· + f 26) (sum_range_succ f 25))
theorem tp_ext (h : ℕ → ℕ → ℕ → ℕ) : tp 25 h = tp 27 fun k b a => if k < 25 then h k b a else 0 := by
  have F : ∀ m, bl (2 ^ 352) (fun b a => if m < 25 then h m b a else 0) * 2 ^ (3168 * m) = if m < 25 then bl (2 ^ 352) (h m) * 2 ^ (3168 * m) else 0 := by
    intro m
    by_cases q : m < 25
    · simp only [q, if_true]
    · simp only [q, if_false, bl_zero, Nat.zero_mul]
  unfold tp
  rw [sum_congr rfl fun m _ => F m, sum27, if_neg (by omega), if_neg (by omega), add_zero, add_zero]
  exact sum_congr rfl fun k hk => (if_pos (mem_range.mp hk)).symm

/-- The offset of a strip. -/
def oo (k : ℕ) : ℕ := if k = 25 then 0 else 2 ^ 181
theorem tp_const (n c : ℕ) : tp n (fun _ _ _ => c) = c * packSum 352 (9 * n) fun _ => 1 := by
  induction n with
  | zero => simp [tp]
  | succ n ih =>
    rw [tp, sum_range_succ]
    change tp n _ + _ = _
    rw [ih, show 9 * (n + 1) = 9 * n + 9 by ring, packSum, packSum, sum_range_add, Nat.mul_add]
    refine congrArg₂ (· + ·) rfl ?_
    rw [bl_pack, packSum, sum_mul, mul_sum]
    exact sum_congr rfl fun j _ => by rw [show 352 * (9 * n + j) = 3168 * n + 352 * j by ring, pow_add]; ring
theorem offS_eq : offS = tp 27 fun k _ _ => oo k := by
  have h : tp 27 (fun k _ _ => oo k) = tp 25 (fun _ _ _ => 2 ^ 181) + bl (2 ^ 352) (fun _ _ => 2 ^ 181) * 2 ^ (3168 * 26) := by
    unfold tp
    rw [sum27]
    have e : bl (2 ^ 352) (fun _ _ => oo 25) = 0 := bl_zero _
    rw [e, Nat.zero_mul, add_zero]
    refine congrArg₂ (· + ·) (sum_congr rfl fun k hk => ?_) (congrArg (· * _) (congrArg (bl _) (funext fun _ => funext fun _ => if_neg (by norm_num))))
    have := mem_range.mp hk; simp only [oo, if_neg (show k ≠ 25 by omega)]
  have e : bl (2 ^ 352) (fun _ _ => 2 ^ 181) = 2 ^ 181 * packSum 352 9 fun _ => 1 := by rw [bl_pack, packSum_const]
  rw [h, tp_const, e]
  unfold offS
  rw [na, sl, sl, sl, ones_eq _ _ (by norm_num), ones_eq _ _ (by norm_num), Nat.mul_comm (2 ^ 181), Nat.mul_comm (2 ^ 181)]
theorem u_eq : Nat.shiftLeft (ones 352 225) 42 = tp 25 fun _ _ _ => 2 ^ 42 := by
  rw [tp_const, sl, ones_eq _ _ (by norm_num), Nat.mul_comm]

/-! ### Rows of `N` -/

/-- Three lanes in each block, at the places `0, 3, 6`. -/
def qs (f : ℕ → ℕ → ℕ) : ℕ := ∑ k ∈ range 25, (f k 0 + f k 1 * (2 ^ 352) ^ 3 + f k 2 * (2 ^ 352) ^ 6) * 2 ^ (3168 * k)

theorem xr_eq (W r : ℕ) : xr W r = qs fun k b => wv W r (3 * k + b) := by
  unfold xr
  rw [sm_pack, packSum, qs]
  refine sum_congr rfl fun k _ => ?_
  refine congrArg₂ (· * ·) ?_ rfl
  rw [sm_pack, packSum, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, zero_add, ← pow_mul, ← pow_mul]
  norm_num [na, nm]

/-- The strip of a pair. -/
theorem strip (x x' : ℕ → ℕ) (la d : ℕ) (p q : ℕ → ℕ → ℕ → ℕ) :
    la * (x 0 + (x 1 * 2 ^ 352 + x 2 * 2 ^ 704)) * (x 0 * qs (p 0) + (x 1 * qs (p 1) + x 2 * qs (p 2)) + (x' 0 * qs (q 0) + (x' 1 * qs (q 1) + x' 2 * qs (q 2)))) +
      la * (x' 0 + (x' 1 * 2 ^ 352 + x' 2 * 2 ^ 704)) * (x' 0 * qs (p 0) + (x' 1 * qs (p 1) + x' 2 * qs (p 2)) + (x 0 * qs (q 0) + (x 1 * qs (q 1) + x 2 * qs (q 2)))) +
      d * (qs (q 0) + (qs (q 1) * 2 ^ 352 + qs (q 2) * 2 ^ 704)) =
    tp 25 fun k b a => la * x a * (x 0 * p 0 k b + x 1 * p 1 k b + x 2 * p 2 k b + (x' 0 * q 0 k b + x' 1 * q 1 k b + x' 2 * q 2 k b)) +
      la * x' a * (x' 0 * p 0 k b + x' 1 * p 1 k b + x' 2 * p 2 k b + (x 0 * q 0 k b + x 1 * q 1 k b + x 2 * q 2 k b)) + d * q a k b := by
  have z : 2 ^ 704 = (2 ^ 352) ^ 2 := by rw [← pow_mul]
  unfold qs tp bl
  rw [z]
  generalize 2 ^ 352 = Z
  simp only [mul_sum, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

theorem strip1 (v : ℕ) (q : ℕ → ℕ → ℕ → ℕ) :
    v * (qs (q 0) + (qs (q 1) * 2 ^ 352 + qs (q 2) * 2 ^ 704)) = tp 25 fun k b a => v * q a k b := by
  have z : 2 ^ 704 = (2 ^ 352) ^ 2 := by rw [← pow_mul]
  unfold qs tp bl
  rw [z]
  generalize 2 ^ 352 = Z
  simp only [mul_sum, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

/-! ### The dot product -/

def dt (h p : ℕ → ℕ → ℕ) : ℕ :=
  h 0 0 * p 0 0 + h 0 1 * p 0 1 + h 0 2 * p 0 2 + h 1 0 * p 1 0 + h 1 1 * p 1 1 + h 1 2 * p 1 2 + h 2 0 * p 2 0 + h 2 1 * p 2 1 + h 2 2 * p 2 2
def rv (p : ℕ → ℕ → ℕ) (b a : ℕ) : ℕ := p (2 - b) (2 - a)

theorem dot9 {h p : ℕ → ℕ → ℕ} (hh : ∀ b a, h b a < 2 ^ 182) (hp : ∀ b a, p b a < 2 ^ 136) :
    slot 352 (bl (2 ^ 352) h * bl (2 ^ 352) (rv p)) 8 = dt h p := by
  rw [bl_pack, bl_pack, show 8 = 9 - 1 from rfl, slot_mul_packSum 352 9 _ _ (2 ^ 318) (by decide) (by decide) (by decide)]
  · simp only [sum_range_succ, sum_range_zero, zero_add]
    simp [rv, dt]
  · intro i j _ _
    calc _ < 2 ^ 182 * 2 ^ 136 := Nat.mul_lt_mul'' (hh _ _) (hp _ _)
      _ = _ := by rw [← pow_add]

/-! ### Forms -/

noncomputable def Hs (R : RegR) (W : ℕ) (s : S) (k : Fin 25) (b a : Fin 3) : ℝ := ∑ e, localF R s a e * ∑ p, incidence s p * NR W (p, e) (k, b)

/-- The kernel object `f` is the form `s`. -/
structure Rep (R : RegR) (W : ℕ) (s : S) (f : Fe) : Prop where
  o : s.1 ≤ s.2
  i : f.i = s.1
  j : f.j = if s.1 = s.2 then 25 else (s.2 : ℕ)
  k : f.k = if s.1 = s.2 then 26 else (s.2 : ℕ)
  st : ∃ h : ℕ → ℕ → ℕ → ℕ, f.S = tp 27 h ∧ (∀ k b a, h k b a < 2 ^ 182) ∧ (∀ b a, h 26 b a = 2 ^ 181) ∧
    ∀ (k : Fin 25) (b a : Fin 3), (h k b a : ℝ) = 2 ^ 181 + 2 ^ 148 * Hs R W s k b a
  en : ∃ p n : ℕ → ℕ → ℕ, f.P = bl (2 ^ 352) (rv p) ∧ f.N = bl (2 ^ 352) (rv n) ∧ (∀ b a, p b a < 2 ^ 136) ∧ (∀ b a, n b a < 2 ^ 136) ∧
    ∀ b a : Fin 3, (p b a : ℝ) - n b a = 2 ^ 112 * localF R s a b

theorem eqn_eq (a b : ℕ) : eqn a b = if a = b then 1 else 0 := by
  unfold eqn
  by_cases h : a = b
  · rw [if_pos h, show Nat.beq a b = true from Nat.beq_eq.mpr h]; rfl
  · rw [if_neg h, show Nat.beq a b = false from by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h]; rfl

theorem inc_mul {R R' : RegR} {W W' : ℕ} {s t : S} {f g : Fe} (hf : Rep R W s f) (hg : Rep R' W' t g) :
    ((eqn f.i g.i + eqn f.j g.k : ℕ) : ℝ) - (eqn f.i g.k + eqn f.j g.i : ℕ) = ∑ p, incidence s p * incidence t p := by
  rw [contract, hf.i, hf.j, hg.i, hg.k]
  simp only [eqn_eq, incidence, delta]
  have a1 := s.1.isLt
  have a2 := s.2.isLt
  have b1 := t.1.isLt
  have b2 := t.2.isLt
  have e (x y : Fin 25) : ((x : ℕ) = (y : ℕ)) = (y = x) := propext ⟨fun h => Fin.ext h.symm, fun h => by rw [h]⟩
  have n1 (x : Fin 25) : ((x : ℕ) = 26) = False := eq_false (by omega)
  have n2 (x : Fin 25) : (25 = (x : ℕ)) = False := eq_false (by omega)
  by_cases h : s.1 = s.2 <;> by_cases h' : t.1 = t.2
  · simp only [if_pos h, if_pos h', e, n1, n2, if_false]; norm_num
  · simp only [if_pos h, if_neg h', e, n1, n2, if_false]; push_cast; ring
  · simp only [if_neg h, if_pos h', e, n1, n2, if_false]; push_cast; ring
  · simp only [if_neg h, if_neg h', e]; push_cast; ring

/-- The trace of two forms. -/
theorem tr_eq (R : RegR) (W : ℕ) (s t : S) : Lift.tr (phi R) (NR W) s t =
    (∑ p, incidence s p * incidence t p) * ∑ b, ∑ a, (Hs R W s t.1 b a - (if t.1 = t.2 then 0 else Hs R W s t.2 b a)) * localF R t a b := by
  rw [phi, Lift.tr_prod]
  congr 1
  have cc (b a : Fin 3) : Hs R W s t.1 b a - (if t.1 = t.2 then 0 else Hs R W s t.2 b a) = ∑ q, incidence t q * Hs R W s q b a :=
    (contract t fun q => Hs R W s q b a).symm
  simp only [cc]
  rw [sum_comm (f := fun b a => (∑ q, incidence t q * Hs R W s q b a) * localF R t a b)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  unfold Hs
  simp only [mul_sum, sum_mul]
  rw [sum_comm (f := fun q e => ∑ p, incidence t q * (localF R s a e * (incidence s p * NR W (p, e) (q, b))) * localF R t a b)]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by ring

/-- **The entry of two forms.** -/
theorem en_sound {R : RegR} {W : ℕ} {s t : S} {f g : Fe} (hf : Rep R W s f) (hg : Rep R W t g) {bias : ℕ} (h : en bias f g < 2 ^ 81) :
    |(bias : ℝ) - en bias f g - 2 ^ 60 * Lift.tr (phi R) (NR W) s t| ≤ 1 := by
  obtain ⟨S, eS, S0, S1, S2⟩ := hf.st
  obtain ⟨p, n, eP, eN, p0, n0, pn⟩ := hg.en
  have S0' : ∀ k b a, S k b a < 2 ^ 352 := fun k b a => (S0 k b a).trans_le (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  have ab := inc_mul hf hg
  have ki : g.i < 27 := by rw [hg.i]; omega
  have kk : g.k < 27 := by rw [hg.k]; split_ifs <;> omega
  unfold en at h ⊢
  simp only [frcN_eq, na, nm, ns] at h ⊢
  rw [eS, slot_tp S0' ki, slot_tp S0' kk, eP, eN, dot9 (S0 _) p0, dot9 (S0 _) n0, dot9 (S0 _) n0, dot9 (S0 _) p0] at h ⊢
  rw [tr_eq, ← ab]
  generalize eqn f.i g.i + eqn f.j g.k = A at *
  generalize eqn f.i g.k + eqn f.j g.i = B at *
  set P := dt (S g.i) p + dt (S g.k) n with hP
  set N := dt (S g.i) n + dt (S g.k) p with hN
  have key : (P : ℝ) - N = 2 ^ 260 * ∑ b, ∑ a, (Hs R W s t.1 b a - (if t.1 = t.2 then 0 else Hs R W s t.2 b a)) * localF R t a b := by
    have x (b a : Fin 3) : (S g.i b a : ℝ) - S g.k b a = 2 ^ 148 * (Hs R W s t.1 b a - (if t.1 = t.2 then 0 else Hs R W s t.2 b a)) := by
      rw [hg.i, S2, hg.k]
      by_cases e : t.1 = t.2
      · rw [if_pos e, if_pos e, S1]; push_cast; ring
      · rw [if_neg e, if_neg e, S2]; ring
    have l : (P : ℝ) - N = ∑ b : Fin 3, ∑ a : Fin 3, ((S g.i b a : ℝ) - S g.k b a) * ((p b a : ℝ) - n b a) := by
      rw [hP, hN]; unfold dt; simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]; push_cast; ring
    rw [l, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun a _ => by rw [x, pn, show (2 : ℝ) ^ 260 = 2 ^ 148 * 2 ^ 112 by rw [← pow_add]]; ring
  generalize (∑ b, ∑ a, (Hs R W s t.1 b a - (if t.1 = t.2 then 0 else Hs R W s t.2 b a)) * localF R t a b) = τ at *
  by_cases c : A + B = 0
  · have cA : A = 0 := by omega
    have cB : B = 0 := by omega
    rw [show Nat.beq (A + B) 0 = true from Nat.beq_eq.mpr c]
    change |(bias : ℝ) - bias - _| ≤ 1
    rw [cA, cB]; norm_num
  · rw [show Nat.beq (A + B) 0 = false from by rw [← Bool.not_eq_true, Nat.beq_eq]; exact c] at h ⊢
    change (cond _ (cond _ _ _) _ : ℕ) < _ at h
    change |(bias : ℝ) - (cond _ (cond _ _ _) _ : ℕ) - _| ≤ 1
    have no : ¬(2417851639229258349412352 < 2 ^ 81) := by norm_num
    rcases c1 : Nat.ble (A * P + B * N) (Nat.shiftLeft bias 200 + (A * N + B * P)) with _ | _
    · rw [c1] at h; exact absurd h no
    rw [c1] at h
    have c1 := Nat.le_of_ble_eq_true c1
    rcases c2 : Nat.blt (Nat.shiftRight (Nat.shiftLeft bias 200 + (A * N + B * P) - (A * P + B * N)) 200) 147573952589676412928 with _ | _
    · rw [c2] at h; exact absurd h no
    change |(bias : ℝ) - ((Nat.shiftRight (Nat.shiftLeft bias 200 + (A * N + B * P) - (A * P + B * N)) 200 : ℕ) : ℝ) - _| ≤ 1
    rw [sl] at c1 ⊢
    set D := bias * 2 ^ 200 + (A * N + B * P) - (A * P + B * N) with hD
    have eD : (D : ℝ) = bias * 2 ^ 200 - (A - B) * (2 ^ 260 * τ) := by rw [hD, Nat.cast_sub c1, ← key]; push_cast; ring
    have sr : Nat.shiftRight D 200 = D / 2 ^ 200 := Nat.shiftRight_eq_div_pow D 200
    rw [sr]
    have m1 : ((D / 2 ^ 200 : ℕ) : ℝ) * 2 ^ 200 ≤ D := by exact_mod_cast Nat.div_mul_le_self D (2 ^ 200)
    have m2 : (D : ℝ) < ((D / 2 ^ 200 : ℕ) + 1 : ℝ) * 2 ^ 200 := by
      have h : D < (D / 2 ^ 200 + 1) * 2 ^ 200 := by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ D (Nat.two_pow_pos 200)
      exact_mod_cast h
    rw [eD] at m1 m2
    generalize ((D / 2 ^ 200 : ℕ) : ℝ) = q at *
    have p200 : (0 : ℝ) < 2 ^ 200 := by positivity
    have s1 : q ≤ bias - 2 ^ 60 * ((A - B) * τ) := by
      refine le_of_mul_le_mul_right (m1.trans (le_of_eq ?_)) p200
      rw [show (2 : ℝ) ^ 260 = 2 ^ 60 * 2 ^ 200 by rw [← pow_add]]; ring
    have s2 : bias - 2 ^ 60 * ((A - B) * τ) < q + 1 := by
      refine lt_of_mul_lt_mul_right (lt_of_eq_of_lt ?_ m2) p200.le
      rw [show (2 : ℝ) ^ 260 = 2 ^ 60 * 2 ^ 200 by rw [← pow_add]]; ring
    rw [abs_le]; constructor <;> linarith only [s1, s2]

end T25.Ref.Cell.Tr
