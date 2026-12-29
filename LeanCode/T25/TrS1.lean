import T25.TrF
import T25.CellRegS

/-! # The trace test of a region is sound: `sqK … = true → SqOk …` -/

namespace T25.Ref.Cell.Tr
open Finset CAP T25.Pd

/-! ### Points -/

noncomputable def pnv (g W i : ℕ) : Pn := ⟨i, kk g i 0, kk g i 1, kk g i 2, xr W (3 * i + 0), xr W (3 * i + 1), xr W (3 * i + 2),
  xr W (3 * i + 0) + (xr W (3 * i + 1) * 2 ^ 352 + xr W (3 * i + 2) * 2 ^ 704)⟩
theorem pn_eq (g W i : ℕ) (F : Pn → Bool) : pn g W i F = F (pnv g W i) := by
  unfold pn; simp only [frcN_eq, na, nm, sl]; rfl
noncomputable def pl (g W : ℕ) : ℕ → List Pn
  | 0 => []
  | n + 1 => pnv g W n :: pl g W n
theorem pns_eq (g W n : ℕ) : ∀ F, pns g W n F = F (pl g W n) := by
  induction n with
  | zero => intro F; rfl
  | succ n ih =>
    intro F
    change pn g W n (fun p => pns g W n fun l => F (p :: l)) = _
    rw [pn_eq, ih]; rfl

/-! ### The strip and the entries of a pair -/

/-- The row `3 i + a` of `N`. -/
noncomputable def pw (W i a k b : ℕ) : ℕ := wv W (3 * i + a) (3 * k + b)
theorem xr_pw (W i a : ℕ) : xr W (3 * i + a) = qs (pw W i a) := xr_eq W (3 * i + a)

/-- One lane of the strip. -/
def al1 (x x' : ℕ → ℕ) (la d : ℕ) (p q : ℕ → ℕ → ℕ → ℕ) (k b a : ℕ) : ℕ :=
  la * x a * (x 0 * p 0 k b + x 1 * p 1 k b + x 2 * p 2 k b + (x' 0 * q 0 k b + x' 1 * q 1 k b + x' 2 * q 2 k b)) +
      la * x' a * (x' 0 * p 0 k b + x' 1 * p 1 k b + x' 2 * p 2 k b + (x 0 * q 0 k b + x 1 * q 1 k b + x 2 * q 2 k b)) + d * q a k b

theorem al1_lt {x x' : ℕ → ℕ} {la d : ℕ} {p q : ℕ → ℕ → ℕ → ℕ} (hx : ∀ a, x a < 2 ^ 22) (hx' : ∀ a, x' a < 2 ^ 22) (hl : la < 2 ^ 88)
    (hd : d < 2 ^ 135) (hp : ∀ a k b, p a k b < 2 ^ 43) (hq : ∀ a k b, q a k b < 2 ^ 43) (k b a : ℕ) : al1 x x' la d p q k b a < 2 ^ 181 := by
  have m {u v s t : ℕ} (h1 : u < 2 ^ s) (h2 : v < 2 ^ t) : u * v < 2 ^ (s + t) := by rw [pow_add]; exact Nat.mul_lt_mul'' h1 h2
  have a1 := m (hx 0) (hp 0 k b)
  have a2 := m (hx 1) (hp 1 k b)
  have a3 := m (hx 2) (hp 2 k b)
  have a4 := m (hx' 0) (hq 0 k b)
  have a5 := m (hx' 1) (hq 1 k b)
  have a6 := m (hx' 2) (hq 2 k b)
  have b1 := m (hx' 0) (hp 0 k b)
  have b2 := m (hx' 1) (hp 1 k b)
  have b3 := m (hx' 2) (hp 2 k b)
  have b4 := m (hx 0) (hq 0 k b)
  have b5 := m (hx 1) (hq 1 k b)
  have b6 := m (hx 2) (hq 2 k b)
  unfold al1
  set E := x 0 * p 0 k b + x 1 * p 1 k b + x 2 * p 2 k b + (x' 0 * q 0 k b + x' 1 * q 1 k b + x' 2 * q 2 k b) with hE
  set E' := x' 0 * p 0 k b + x' 1 * p 1 k b + x' 2 * p 2 k b + (x 0 * q 0 k b + x 1 * q 1 k b + x 2 * q 2 k b) with hE'
  have e1 : E < 2 ^ 68 := by rw [hE]; norm_num at *; omega
  have e2 : E' < 2 ^ 68 := by rw [hE']; norm_num at *; omega
  have c1 := m (m hl (hx a)) e1
  have c2 := m (m hl (hx' a)) e2
  have c3 := m hd (hq a k b)
  norm_num at c1 c2 c3 ⊢
  omega

/-- The strip of a form from its lanes. -/
noncomputable def hh (f g : ℕ → ℕ → ℕ → ℕ) (k b a : ℕ) : ℕ := oo k + (if k < 25 then f k b a else 0) - (if k < 25 then g k b a else 0)
theorem hh_eq {f g : ℕ → ℕ → ℕ → ℕ} (hg : ∀ k b a, g k b a < 2 ^ 181) : offS + tp 25 f - tp 25 g = tp 27 (hh f g) := by
  rw [offS_eq, tp_ext f, tp_ext g, tp_add, tp_sub]
  · rfl
  · intro k b a
    split_ifs with h
    · unfold oo; rw [if_neg (by omega)]; have := hg k b a; omega
    · omega
theorem hh_lt {f g : ℕ → ℕ → ℕ → ℕ} (hf : ∀ k b a, f k b a < 2 ^ 181) (k b a : ℕ) : hh f g k b a < 2 ^ 182 := by
  have h1 : oo k ≤ 2 ^ 181 := by unfold oo; split_ifs <;> omega
  have h2 := hf k b a
  unfold hh
  norm_num at *
  split_ifs <;> omega
theorem hh_26 {f g : ℕ → ℕ → ℕ → ℕ} (b a : ℕ) : hh f g 26 b a = 2 ^ 181 := by simp [hh, oo]
theorem hh_val {f g : ℕ → ℕ → ℕ → ℕ} (hg : ∀ k b a, g k b a < 2 ^ 181) (k : Fin 25) (b a : ℕ) :
    (hh f g k b a : ℝ) = 2 ^ 181 + ((f k b a : ℝ) - g k b a) := by
  have hk := k.isLt
  have := hg k b a
  unfold hh oo
  rw [if_neg (by omega), if_pos hk, if_pos hk, Nat.cast_sub (by omega)]
  push_cast; ring

/-- The entries of a product of two vectors, in reverse order. -/
theorem rev2 (la : ℕ) (x y : ℕ → ℕ) :
    la * (x 2 + (x 1 * 2 ^ 352 + x 0 * 2 ^ 704)) * (y 2 + (y 1 * 2 ^ 1056 + y 0 * 2 ^ 2112)) = bl (2 ^ 352) (rv fun b a => la * (x a * y b)) := by
  rw [show 2 ^ 704 = (2 ^ 352) ^ 2 by rw [← pow_mul], show 2 ^ 1056 = (2 ^ 352) ^ 3 by rw [← pow_mul], show 2 ^ 2112 = (2 ^ 352) ^ 6 by rw [← pow_mul]]
  generalize 2 ^ 352 = Z
  simp only [bl, rv, Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 from rfl]
  ring
theorem revd (v : ℕ) : v * idm = bl (2 ^ 352) (rv fun b a => if a = b then v else 0) := by
  have : idm = 1 + ((2 ^ 352) ^ 4 + (2 ^ 352) ^ 8) := by
    unfold idm; rw [na, na, sl, sl, ← pow_mul, ← pow_mul]; norm_num
  rw [this]
  generalize 2 ^ 352 = Z
  simp only [bl, rv, Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 from rfl]
  norm_num
  ring
theorem rv_add (Z : ℕ) (p q : ℕ → ℕ → ℕ) : bl Z (rv p) + bl Z (rv q) = bl Z (rv fun b a => p b a + q b a) := bl_add Z _ _

variable {R : Rg} {l a b nu : ℕ} {C : Cs}

theorem rc_kk (c : ℕ) (i : Fin 25) (a : Fin 3) : rc c i a = ((kk c i a : ℝ) - 2097152) / 2 ^ 20 := by
  fin_cases a
  · change rc c i 0 = _; rw [rc0]; unfold zz; push_cast; rfl
  · change rc c i 1 = _; rw [rc1]; unfold zz; push_cast; rfl
  · change rc c i 2 = _; rw [rc2]; unfold zz; push_cast; rfl

theorem NR_pw (W : ℕ) (i k : Fin 25) (a b : Fin 3) : NR W (i, a) (k, b) = ((pw W i a k b : ℝ) - 2 ^ 42) / 2 ^ 36 := rfl

/-- **The form of a pair.** -/
theorem pair_rep (W : ℕ) {i j : Fin 25} (hij : i < j) : ∃ f, Rep (rgR R l a b nu C) W (i, j) f ∧ ∀ F,
    pairF offS idm (slot 48 l (ix i j) * slot 40 a (ix i j)) (slot 48 l (ix i j) * slot 40 b (ix i j)) (pnv R.g W i) (pnv R.g W j) F = F f := by
  have ne : i ≠ j := hij.ne
  have l0 := slot_lt 48 l (ix i j)
  have a0 := slot_lt 40 a (ix i j)
  have b0 := slot_lt 40 b (ix i j)
  have eF (c e : Fin 3) : 2 ^ 112 * localF (rgR R l a b nu C) (i, j) c e =
      ((slot 48 l (ix i j) * slot 40 a (ix i j) : ℕ) : ℝ) * ((kk R.g i c : ℝ) - kk R.g j c) * ((kk R.g i e : ℝ) - kk R.g j e) -
        if c = e then ((slot 48 l (ix i j) * slot 40 b (ix i j) : ℕ) : ℝ) *
          (((kk R.g i 0 : ℝ) - kk R.g j 0) ^ 2 + ((kk R.g i 1 : ℝ) - kk R.g j 1) ^ 2 + ((kk R.g i 2 : ℝ) - kk R.g j 2) ^ 2) else 0 := by
    have n := nq3 (rc R.g i - rc R.g j)
    simp only [PiLp.sub_apply, rc_kk] at n
    simp only [localF, if_neg ne, if_pos hij, rgR, n, PiLp.sub_apply, rc_kk, Fin.val_zero, Fin.val_one, Fin.val_two]
    push_cast
    split_ifs <;> ring
  have lla : slot 48 l (ix i j) * slot 40 a (ix i j) < 2 ^ 88 := by
    calc _ < 2 ^ 48 * 2 ^ 40 := Nat.mul_lt_mul'' l0 a0
      _ = _ := by norm_num
  have llb : slot 48 l (ix i j) * slot 40 b (ix i j) < 2 ^ 88 := by
    calc _ < 2 ^ 48 * 2 ^ 40 := Nat.mul_lt_mul'' l0 b0
      _ = _ := by norm_num
  generalize slot 48 l (ix i j) * slot 40 a (ix i j) = la at *
  generalize slot 48 l (ix i j) * slot 40 b (ix i j) = lb at *
  let x (c : ℕ) : ℕ := kk R.g i c - kk R.g j c
  let x' (c : ℕ) : ℕ := kk R.g j c - kk R.g i c
  have hx (c : ℕ) : x c < 2 ^ 22 := (Nat.sub_le _ _).trans_lt (kk_lt _ _ _)
  have hx' (c : ℕ) : x' c < 2 ^ 22 := (Nat.sub_le _ _).trans_lt (kk_lt _ _ _)
  have xr (c : ℕ) : (kk R.g i c : ℝ) - kk R.g j c = (x c : ℝ) - x' c := by
    change _ = ((kk R.g i c - kk R.g j c : ℕ) : ℝ) - ((kk R.g j c - kk R.g i c : ℕ) : ℝ)
    rcases le_total (kk R.g i c) (kk R.g j c) with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring
  have xx (c : ℕ) : (x c : ℝ) * x' c = 0 := by
    change ((kk R.g i c - kk R.g j c : ℕ) : ℝ) * ((kk R.g j c - kk R.g i c : ℕ) : ℝ) = 0
    rcases le_total (kk R.g i c) (kk R.g j c) with h | h
    · rw [Nat.sub_eq_zero_of_le h]; push_cast; ring
    · rw [Nat.sub_eq_zero_of_le h]; push_cast; ring
  simp only [xr] at eF
  let d : ℕ := lb * (x 0 * x 0 + x' 0 * x' 0 + (x 1 * x 1 + x' 1 * x' 1 + (x 2 * x 2 + x' 2 * x' 2)))
  have dr : (d : ℝ) = lb * (((x 0 : ℝ) - x' 0) ^ 2 + ((x 1 : ℝ) - x' 1) ^ 2 + ((x 2 : ℝ) - x' 2) ^ 2) := by
    change ((lb * _ : ℕ) : ℝ) = _
    push_cast
    linear_combination 2 * (lb : ℝ) * (xx 0) + 2 * (lb : ℝ) * (xx 1) + 2 * (lb : ℝ) * (xx 2)
  have dl : d < 2 ^ 135 := by
    have s {y : ℕ} (h : y < 2 ^ 22) : y * y < 2 ^ 44 := by
      calc _ < 2 ^ 22 * 2 ^ 22 := Nat.mul_lt_mul'' h h
        _ = _ := by norm_num
    have t : x 0 * x 0 + x' 0 * x' 0 + (x 1 * x 1 + x' 1 * x' 1 + (x 2 * x 2 + x' 2 * x' 2)) < 2 ^ 47 := by
      have := s (hx 0); have := s (hx 1); have := s (hx 2); have := s (hx' 0); have := s (hx' 1); have := s (hx' 2)
      norm_num at *; omega
    calc _ < 2 ^ 88 * 2 ^ 47 := Nat.mul_lt_mul'' llb t
      _ = _ := by norm_num
  simp only [← dr] at eF
  have wl (i a k b : ℕ) : pw W i a k b < 2 ^ 43 := wv_lt _ _ _
  refine ⟨⟨i, j, j,
    offS + (la * (x 0 + (x 1 * 2 ^ 352 + x 2 * 2 ^ 704)) * (x 0 * qs (pw W i 0) + (x 1 * qs (pw W i 1) + x 2 * qs (pw W i 2)) +
        (x' 0 * qs (pw W j 0) + (x' 1 * qs (pw W j 1) + x' 2 * qs (pw W j 2)))) +
      la * (x' 0 + (x' 1 * 2 ^ 352 + x' 2 * 2 ^ 704)) * (x' 0 * qs (pw W i 0) + (x' 1 * qs (pw W i 1) + x' 2 * qs (pw W i 2)) +
        (x 0 * qs (pw W j 0) + (x 1 * qs (pw W j 1) + x 2 * qs (pw W j 2)))) +
      d * (qs (pw W j 0) + (qs (pw W j 1) * 2 ^ 352 + qs (pw W j 2) * 2 ^ 704))) -
    (la * (x 0 + (x 1 * 2 ^ 352 + x 2 * 2 ^ 704)) * (x' 0 * qs (pw W i 0) + (x' 1 * qs (pw W i 1) + x' 2 * qs (pw W i 2)) +
        (x 0 * qs (pw W j 0) + (x 1 * qs (pw W j 1) + x 2 * qs (pw W j 2)))) +
      la * (x' 0 + (x' 1 * 2 ^ 352 + x' 2 * 2 ^ 704)) * (x 0 * qs (pw W i 0) + (x 1 * qs (pw W i 1) + x 2 * qs (pw W i 2)) +
        (x' 0 * qs (pw W j 0) + (x' 1 * qs (pw W j 1) + x' 2 * qs (pw W j 2)))) +
      d * (qs (pw W i 0) + (qs (pw W i 1) * 2 ^ 352 + qs (pw W i 2) * 2 ^ 704))),
    la * (x 2 + (x 1 * 2 ^ 352 + x 0 * 2 ^ 704)) * (x 2 + (x 1 * 2 ^ 1056 + x 0 * 2 ^ 2112)) +
      la * (x' 2 + (x' 1 * 2 ^ 352 + x' 0 * 2 ^ 704)) * (x' 2 + (x' 1 * 2 ^ 1056 + x' 0 * 2 ^ 2112)),
    la * (x 2 + (x 1 * 2 ^ 352 + x 0 * 2 ^ 704)) * (x' 2 + (x' 1 * 2 ^ 1056 + x' 0 * 2 ^ 2112)) +
      la * (x' 2 + (x' 1 * 2 ^ 352 + x' 0 * 2 ^ 704)) * (x 2 + (x 1 * 2 ^ 1056 + x 0 * 2 ^ 2112)) + d * idm⟩, ?_, fun F => ?_⟩
  · refine ⟨hij.le, rfl, (if_neg ne).symm, (if_neg ne).symm, ⟨hh (al1 x x' la d (pw W i) (pw W j)) (al1 x x' la d (pw W j) (pw W i)), ?_, ?_, ?_, ?_⟩,
      ⟨fun b a => la * (x a * x b) + la * (x' a * x' b), fun b a => la * (x a * x' b) + la * (x' a * x b) + if a = b then d else 0, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [← hh_eq (al1_lt hx hx' lla dl (wl j) (wl i))]
      change _ - _ = _ - tp 25 (fun k b a => _)
      unfold al1
      rw [← strip x x' la d (pw W i) (pw W j), ← strip x x' la d (pw W j) (pw W i)]
      rw [add_comm (x' 0 * qs (pw W i 0) + _) (x 0 * qs (pw W j 0) + _), add_comm (x 0 * qs (pw W i 0) + _) (x' 0 * qs (pw W j 0) + _)]
    · exact hh_lt (al1_lt hx hx' lla dl (wl i) (wl j))
    · exact hh_26
    · intro k β α
      rw [hh_val (al1_lt hx hx' lla dl (wl j) (wl i))]
      refine congrArg (fun z : ℝ => 2 ^ 181 + z) ?_
      have e : (2 : ℝ) ^ 148 * Hs (rgR R l a b nu C) W (i, j) k β α =
          ∑ e : Fin 3, (2 ^ 112 * localF (rgR R l a b nu C) (i, j) α e) * ((pw W i e k β : ℝ) - pw W j e k β) := by
        rw [Hs, mul_sum]
        refine sum_congr rfl fun e _ => ?_
        rw [contract, if_neg ne, NR_pw, NR_pw]; ring
      rw [e]
      simp only [eF, Fin.sum_univ_three]
      unfold al1
      push_cast
      fin_cases α <;> simp <;> ring
    · simp only
      rw [rev2 la x x, rev2 la x' x', rv_add]
    · simp only
      rw [rev2 la x x', rev2 la x' x, revd, rv_add, rv_add]
    · intro b a
      have m {u v : ℕ} (h1 : u < 2 ^ 22) (h2 : v < 2 ^ 22) : la * (u * v) < 2 ^ 88 * (2 ^ 22 * 2 ^ 22) := Nat.mul_lt_mul'' lla (Nat.mul_lt_mul'' h1 h2)
      have m1 := m (hx a) (hx b)
      have m2 := m (hx' a) (hx' b)
      simp only
      norm_num at *; omega
    · intro b a
      have m {u v : ℕ} (h1 : u < 2 ^ 22) (h2 : v < 2 ^ 22) : la * (u * v) < 2 ^ 88 * (2 ^ 22 * 2 ^ 22) := Nat.mul_lt_mul'' lla (Nat.mul_lt_mul'' h1 h2)
      have m1 := m (hx a) (hx' b)
      have m2 := m (hx' a) (hx b)
      have m3 : (if a = b then d else 0) < 2 ^ 135 := by split_ifs <;> omega
      simp only
      generalize (if a = b then d else 0) = d' at *
      norm_num at *; omega
    · intro b a
      rw [eF]
      by_cases h : a = b
      · subst h; simp only [if_true]; push_cast; ring
      · have h' : ¬((a : ℕ) = b) := fun e => h (Fin.ext e)
        simp only [if_neg h, if_neg h']; push_cast; ring
  · unfold pairF
    simp only [frcN_eq]
    simp only [na, nm, ns, sl, pnv, xr_pw, v3, ls]
    rfl

/-- **The form of a point.** -/
theorem pt_rep (W : ℕ) (i : Fin 25) : ∃ f, Rep (rgR R l a b nu C) W (i, i) f ∧ ∀ F,
    ptF offS idm (Nat.shiftLeft (ones 352 225) 42) (Nat.shiftLeft (slot 40 nu i) 80) (pnv R.g W i) F = F f := by
  have n0 := slot_lt 40 nu i
  have eF (c e : Fin 3) : 2 ^ 112 * localF (rgR R l a b nu C) (i, i) c e = if c = e then ((slot 40 nu i * 2 ^ 80 : ℕ) : ℝ) else 0 := by
    simp only [localF, if_true, rgR]
    push_cast
    split_ifs <;> ring
  rw [show Nat.shiftLeft (slot 40 nu i) 80 = slot 40 nu i * 2 ^ 80 from Nat.shiftLeft_eq _ _]
  have vl : slot 40 nu i * 2 ^ 80 < 2 ^ 120 := by
    calc _ < 2 ^ 40 * 2 ^ 80 := Nat.mul_lt_mul_of_pos_right n0 (by positivity)
      _ = _ := by norm_num
  obtain ⟨v, hv⟩ : ∃ v, v = slot 40 nu i * 2 ^ 80 := ⟨_, rfl⟩
  rw [← hv] at vl ⊢
  simp only [← hv] at eF
  have wl (a k b : ℕ) : v * pw W i a k b < 2 ^ 181 := by
    calc _ < 2 ^ 120 * 2 ^ 43 := Nat.mul_lt_mul'' vl (wv_lt _ _ _)
      _ ≤ _ := by norm_num
  have wl' : v * 2 ^ 42 < 2 ^ 181 := by
    calc _ < 2 ^ 120 * 2 ^ 42 := Nat.mul_lt_mul_of_pos_right vl (by positivity)
      _ ≤ _ := by norm_num
  refine ⟨⟨i, 25, 26, offS + v * (qs (pw W i 0) + (qs (pw W i 1) * 2 ^ 352 + qs (pw W i 2) * 2 ^ 704)) - v * tp 25 (fun _ _ _ => 2 ^ 42), v * idm, 0⟩, ?_, fun F => ?_⟩
  · refine ⟨le_rfl, rfl, (if_pos rfl).symm, (if_pos rfl).symm, ⟨hh (fun k b a => v * pw W i a k b) (fun _ _ _ => v * 2 ^ 42), ?_, ?_, ?_, ?_⟩,
      ⟨fun b a => if a = b then v else 0, fun _ _ => 0, revd v, ?_, ?_, ?_, ?_⟩⟩
    · rw [← hh_eq fun _ _ _ => wl', ← strip1 v (pw W i)]
      have : v * tp 25 (fun _ _ _ => 2 ^ 42) = tp 25 fun _ _ _ => v * 2 ^ 42 := by rw [tp_const, tp_const, Nat.mul_assoc]
      rw [← this]
    · exact hh_lt fun k b a => wl a k b
    · exact hh_26
    · intro k β α
      rw [hh_val fun _ _ _ => wl']
      refine congrArg (fun z : ℝ => 2 ^ 181 + z) ?_
      have e : (2 : ℝ) ^ 148 * Hs (rgR R l a b nu C) W (i, i) k β α = ∑ e : Fin 3, (2 ^ 112 * localF (rgR R l a b nu C) (i, i) α e) * ((pw W i e k β : ℝ) - 2 ^ 42) := by
        rw [Hs, mul_sum]
        refine sum_congr rfl fun e _ => ?_
        rw [contract, if_pos rfl, NR_pw]; ring
      rw [e]
      simp only [eF, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
      push_cast; ring
    · exact (bl_zero _).symm
    · intro b a
      simp only
      split_ifs
      · exact vl.trans (by norm_num)
      · positivity
    · intro b a; positivity
    · intro b a
      rw [eF]
      by_cases h : a = b
      · subst h; simp
      · have h' : ¬((a : ℕ) = b) := fun e => h (Fin.ext e)
        simp [h, h']
  · unfold ptF
    simp only [frcN_eq]
    simp only [na, nm, ns, pnv, xr_pw, u_eq]

end T25.Ref.Cell.Tr
