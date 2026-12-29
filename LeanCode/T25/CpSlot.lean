import T25.CpSlotK
import T25.RefSlot
import T25.CnKind

/-! The scalar inequalities with a constant: soundness of the kernel checks of `T25/CpSlotK.lean`. -/

namespace T25.Ref.Cert
open MvPolynomial Finset Kro
set_option maxRecDepth 100000

section ring
variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
theorem map_difC (g b c : ℕ) (B : Bx R) : f (difC (ringAr R) g b c B) = difC (ringAr S) g b c (B.map f) := by
  have h := map_dif0 f g b B
  unfold difC
  simp only [ar_add, ar_mul, ar_bind, map_add, map_mul, h, num, ar_int, map_intCast]
  rfl
theorem map_bxC0 (V g b c N w0 w1 : ℕ) (P0 P1 : ℤ) (x y v : R) :
    f (bxC0 (ringAr R) V g b c N w0 w1 P0 P1 x y v) = bxC0 (ringAr S) V g b c N w0 w1 P0 P1 (f x) (f y) (f v) := by
  simp [bxC0, boxB, map_difC, num, Bx.map, map_ofNat f]
theorem map_bxC1 (V g b c N w0 w1 : ℕ) (P0 P1 : ℤ) (x y v : R) :
    f (bxC1 (ringAr R) V g b c N w0 w1 P0 P1 x y v) = bxC1 (ringAr S) V g b c N w0 w1 P0 P1 (f x) (f y) (f v) := by
  simp [bxC1, boxB, map_difC, map_dif1, num, Bx.map, map_ofNat f]
end ring

theorem T.difC {B : Bx (MvPolynomial (Fin 3) ℤ)} {g b c : ℕ} (hg : g ≤ 100) (hc : c ≤ 2 ^ 34) (h1 : T 0 0 1 (2 ^ 23) B.Ns) (h2 : T 1 0 1 (2 ^ 24) B.Nr)
    (h3 : T 0 0 1 (2 ^ 21) B.D) (h4 : T 1 0 0 2 B.X) (h5 : T 2 1 1 (2 ^ 51) B.H) (h6 : T 2 1 1 (2 ^ 54) B.P)
    (h7 : T 2 1 1 (2 ^ 55) B.Q) : T 11 4 10 (2 ^ 414) (difC (ringAr _) g b c B) := by
  have a := h2.mul h1
  have h := h5.mul h5
  have m6 := T.num (n := 1600) (M := 1600) (by norm_num)
  have mc := T.num (n := c) (M := 2 ^ 34) (by exact_mod_cast hc)
  exact ((T.dif0 hg h1 h2 h3 h4 h5 h6 h7).add ((m6.mul ((a.mul a).mul a)).mul ((h.mul h).mul mc))).mono (by decide) (by decide) (by decide) (by decide)

theorem T.bxC0 {V g b c S w0 w1 : ℕ} {P0 P1 : ℤ} (hg : g ≤ 100) (hc : c ≤ 2 ^ 34) (h : Sz V S w0 w1 P0 P1) :
    T 11 4 10 (2 ^ 415) (bxC0 (ringAr _) V g b c S w0 w1 P0 P1 (X 0) (X 1) (X 2)) :=
  T.boxB h _ fun _ _ h1 h2 h3 h4 h5 h6 h7 _ => (T.difC hg hc h1 h2 h3 h4 h5 h6 h7).mono le_rfl le_rfl le_rfl (pow_le_pow_right₀ (by norm_num) (by norm_num))
theorem T.bxC1 {V g b c S w0 w1 : ℕ} {P0 P1 : ℤ} (hg : g ≤ 100) (hc : c ≤ 2 ^ 34) (h : Sz V S w0 w1 P0 P1) :
    T 11 4 10 (2 ^ 415) (bxC1 (ringAr _) V g b c S w0 w1 P0 P1 (X 0) (X 1) (X 2)) :=
  T.boxB h _ fun _ _ h1 h2 h3 h4 h5 h6 h7 h8 => ((T.difC hg hc h1 h2 h3 h4 h5 h6 h7).add
    (h8.mul (T.dif1 hg h1 h2 h3 h4 h5 h6 h7))).mono (by decide) (by decide) (by decide) (by decide)

theorem difC_eq (g b c : ℕ) {s r D X H p q : ℝ} (hs : s ≠ 0) (hr : r ≠ 0) :
    difC (ringAr ℝ) g b c ⟨s * D, r * D * X, D, X, H, p * H, q * H⟩ =
      1600 * 2 ^ 34 * H ^ 4 * (r ^ 3 * s ^ 3 * D ^ 6 * X ^ 3) *
        (truth (g / 100) s r p q 0 - pol (fun k => wt b k) p q 0 + (c : ℝ) / 2 ^ 34) := by
  unfold difC
  rw [mul_add, ← dif0_eq g b hs hr]
  simp only [ar_add, ar_mul, ar_bind, num, ar_int, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_ofNat]
  ring

/-- The inequality at one point, for the two ends of the range of `L`. -/
def PtC (V g b c : ℕ) (s u t : ℝ) : Prop :=
  ∀ L : ℝ, 0 ≤ L → L ≤ (V / 2 ^ 40 - (u ^ 2 + t)) / 2 →
    pol (fun k => wt b k) (((s + u) ^ 2 - s ^ 2 - (u ^ 2 + t)) / 2) (u ^ 2 + t) L ≤
      truth (g / 100) s (s + u) (((s + u) ^ 2 - s ^ 2 - (u ^ 2 + t)) / 2) (u ^ 2 + t) L + (c : ℝ) / 2 ^ 34

theorem affine_endC {γ s r p q L M e : ℝ} {b : Fin 11 → ℝ} (h0 : 0 ≤ truth γ s r p q 0 - pol b p q 0 + e)
    (h1 : 0 ≤ truth γ s r p q M - pol b p q M + e) (hL : 0 ≤ L) (hM : L ≤ M) : pol b p q L ≤ truth γ s r p q L + e := by
  rcases hL.eq_or_lt with rfl | hL
  · linarith
  have hM' : 0 < M := hL.trans_le hM
  have f : truth γ s r p q L - pol b p q L = (1 - L / M) * (truth γ s r p q 0 - pol b p q 0) + L / M * (truth γ s r p q M - pol b p q M) := by
    unfold truth pol
    field_simp
    ring
  have a : 0 ≤ L / M := by positivity
  have c : L / M ≤ 1 := (div_le_one hM').mpr hM
  have := add_nonneg (mul_nonneg (sub_nonneg.mpr c) h0) (mul_nonneg a h1)
  linarith

/-- The kernel test of a leaf. -/
def leafC (wd V g b c S w0 w1 : ℕ) (P0 P1 : ℤ) : Prop :=
  nonneg wd 660 (bxC0 intAr V g b c S w0 w1 P0 P1 (pw wd) (pw (Nat.mul wd 12)) (pw (Nat.mul wd 60))) = true ∧
  nonneg wd 660 (bxC1 intAr V g b c S w0 w1 P0 P1 (pw wd) (pw (Nat.mul wd 12)) (pw (Nat.mul wd 60))) = true

theorem eval_bxC {S : Type} [CommRing S] (f : MvPolynomial (Fin 3) ℤ →+* S) (V g b c N w0 w1 : ℕ) (P0 P1 : ℤ) :
    f (bxC0 (ringAr _) V g b c N w0 w1 P0 P1 (X 0) (X 1) (X 2)) = bxC0 (ringAr S) V g b c N w0 w1 P0 P1 (f (X 0)) (f (X 1)) (f (X 2)) ∧
    f (bxC1 (ringAr _) V g b c N w0 w1 P0 P1 (X 0) (X 1) (X 2)) = bxC1 (ringAr S) V g b c N w0 w1 P0 P1 (f (X 0)) (f (X 1)) (f (X 2)) :=
  ⟨map_bxC0 f .., map_bxC1 f ..⟩

theorem leaf_C {V g b c S w0 w1 : ℕ} {P0 P1 : ℤ} (hg : g ≤ 100) (hc : c ≤ 2 ^ 34) (z : Sz V S w0 w1 P0 P1) (h : leafC 417 V g b c S w0 w1 P0 P1)
    {s u w t : ℝ} (hs0 : 0 < s) (hr0 : 0 < s + u) (hs1 : (S : ℝ) ≤ 2 ^ 20 * s) (hs2 : 2 ^ 20 * s < S + 2)
    (hu1 : (P0 : ℝ) ≤ 2 ^ 20 * u) (hu2 : 2 ^ 20 * u < P1) (hw1 : (w0 : ℝ) ≤ w) (hw2 : w < w1)
    (ht : w * (V - (2 ^ 20 * u) ^ 2) = 64 * (2 ^ 40 * t)) : PtC V g b c s u t := by
  obtain ⟨v, hv, ev⟩ := mob hs1 hs2
  obtain ⟨x, hx, ex⟩ := mob hu1 hu2
  obtain ⟨y, hy, ey⟩ := mob hw1 hw2
  have pt : ∀ i, 0 ≤ (![x, y, v] : Fin 3 → ℝ) i := by intro i; fin_cases i <;> assumption
  have pe : (pw 417 : ℤ) = eval (fun i => (2 : ℤ) ^ (417 * gs i)) (X 0 : MvPolynomial (Fin 3) ℤ) ∧
      pw (Nat.mul 417 12) = eval (fun i => (2 : ℤ) ^ (417 * gs i)) (X 1 : MvPolynomial (Fin 3) ℤ) ∧
      pw (Nat.mul 417 60) = eval (fun i => (2 : ℤ) ^ (417 * gs i)) (X 2 : MvPolynomial (Fin 3) ℤ) := by
    simp only [eval_X]
    exact ⟨pw_cast _, pw_cast _, pw_cast _⟩
  unfold leafC at h
  rw [intAr_eq, pe.1, pe.2.1, pe.2.2, ← (eval_bxC (eval _) V g b c S w0 w1 P0 P1).1, ← (eval_bxC (eval _) V g b c S w0 w1 P0 P1).2] at h
  have a0 := nonneg_sound (T.bxC0 hg hc z) (by norm_num) h.1 pt
  have a1 := nonneg_sound (T.bxC1 hg hc z) (by norm_num) h.2 pt
  rw [show aeval (![x, y, v] : Fin 3 → ℝ) (bxC0 (ringAr _) V g b c S w0 w1 P0 P1 (X 0) (X 1) (X 2)) = _ from
    (eval_bxC (aeval (R := ℤ) (![x, y, v] : Fin 3 → ℝ)).toRingHom V g b c S w0 w1 P0 P1).1] at a0
  rw [show aeval (![x, y, v] : Fin 3 → ℝ) (bxC1 (ringAr _) V g b c S w0 w1 P0 P1 (X 0) (X 1) (X 2)) = _ from
    (eval_bxC (aeval (R := ℤ) (![x, y, v] : Fin 3 → ℝ)).toRingHom V g b c S w0 w1 P0 P1).2] at a1
  have q0 : (aeval (R := ℤ) (![x, y, v] : Fin 3 → ℝ)).toRingHom (X 0) = x := aeval_X _ _
  have q1 : (aeval (R := ℤ) (![x, y, v] : Fin 3 → ℝ)).toRingHom (X 1) = y := aeval_X _ _
  have q2 : (aeval (R := ℤ) (![x, y, v] : Fin 3 → ℝ)).toRingHom (X 2) = v := aeval_X _ _
  rw [q0, q1, q2] at a0 a1
  have d1 : 0 < 1 + v := by linarith
  have d2 : 0 < 1 + x := by linarith
  have d3 : 0 < 1 + y := by linarith
  unfold bxC0 at a0
  unfold bxC1 at a1
  rw [boxB_eq ev ex ey ht _ _ _ _ rfl rfl rfl, difC_eq g b c hs0.ne' hr0.ne'] at a0
  rw [boxB_eq ev ex ey ht _ _ _ _ rfl rfl rfl] at a1
  change 0 ≤ difC (ringAr ℝ) g b c _ + _ * dif1 (ringAr ℝ) g b _ at a1
  rw [difC_eq g b c hs0.ne' hr0.ne', dif1_eq g b hs0.ne' hr0.ne', ← mul_add] at a1
  have a0 := nonneg_of_mul_nonneg_right a0 (by positivity)
  have a1 := nonneg_of_mul_nonneg_right a1 (by positivity)
  intro L hL hM
  exact affine_endC a0 (by linarith) hL hM

theorem coverC_sound {V g b c S : ℕ} (hg : g ≤ 100) (hc : c ≤ 2 ^ 34) (hV : V ≤ 2 ^ 40) (hS : S ≤ 2 ^ 21) {s u w t : ℝ} (hs0 : 0 < s) (hr0 : 0 < s + u)
    (hs1 : (S : ℝ) ≤ 2 ^ 20 * s) (hs2 : 2 ^ 20 * s < S + 2) (ht : w * (V - (2 ^ 20 * u) ^ 2) = 64 * (2 ^ 40 * t)) :
    ∀ (T : Tr) (w0 w1 : ℕ) (P0 P1 : ℤ), coverC 417 V g b c S T w0 w1 P0 P1 = true → (P0 : ℝ) ≤ 2 ^ 20 * u → 2 ^ 20 * u < P1 →
      (w0 : ℝ) ≤ w → w < w1 → PtC V g b c s u t := by
  intro T
  induction T with
  | l =>
    intro w0 w1 P0 P1 h hu1 hu2 hw1 hw2
    change (Nat.ble w1 64 && (decide (Int.natAbs P0 ≤ 1048576) && decide (Int.natAbs P1 ≤ 1048576)) && (Nat.ble w0 64) && _ && _) = true at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨c1, c2, c3⟩, c4⟩, c5⟩, c6⟩ := h
    exact leaf_C hg hc ⟨hV, hS, Nat.le_of_ble_eq_true c4, Nat.le_of_ble_eq_true c1, abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩ ⟨c5, c6⟩ hs0 hr0 hs1 hs2 hu1 hu2 hw1 hw2 ht
  | r m a b ia ib =>
    intro w0 w1 P0 P1 h hu1 hu2 hw1 hw2
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    rcases lt_or_ge (2 ^ 20 * u) (m : ℝ) with e | e
    · exact ia _ _ _ _ h1 hu1 e hw1 hw2
    · exact ib _ _ _ _ h2 e hu2 hw1 hw2
  | w m a b ia ib =>
    intro w0 w1 P0 P1 h hu1 hu2 hw1 hw2
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    rcases lt_or_ge w (m : ℝ) with e | e
    · exact ia _ _ _ _ h1 hu1 hu2 hw1 e
    · exact ib _ _ _ _ h2 hu1 hu2 e hw2

/-- The scalar inequality of a class. -/
theorem slotC_sound {C T K V g c lo hi : ℕ} {t : Tr} {l h : ℤ} (H : slotClC C T K V g c lo hi t l h = true) (hg : g ≤ 100) (hV : V ≤ 2 ^ 40)
    {R2 : ℝ} (hR : 2 * R2 * 2 ^ 40 < V) (hlo : 0 < lo) {s : ℝ} (hs1 : (CAP.slot 24 C c : ℝ) < 2 ^ 20 * s) (hs2 : 2 ^ 20 * s < CAP.slot 24 C c + 2) :
    SlotC (g / 100) R2 (fun k => wt (CAP.slot 484 T c) k) ((CAP.slot 34 K c : ℕ) / 2 ^ 34) s (lo / 10000) (hi / 10000) := by
  have hc : CAP.slot 34 K c ≤ 2 ^ 34 := (CAP.slot_lt _ _ _).le
  unfold slotClC at H
  rw [frcN_eq, frcN_eq, frcN_eq] at H
  generalize CAP.slot 34 K c = kc at H hc ⊢
  generalize CAP.slot 484 T c = b at H ⊢
  generalize CAP.slot 24 C c = S at H hs1 hs2
  simp only [Bool.and_eq_true] at H
  obtain ⟨⟨⟨S1, S2⟩, rg⟩, cv⟩ := H
  have S1 := Nat.le_of_ble_eq_true S1
  have S2 := Nat.le_of_ble_eq_true S2
  have hs0 : 0 < s := by
    have : (1 : ℝ) ≤ S := by exact_mod_cast S1
    linarith
  intro r q L h1 h2 hq hL hM
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) h1
  have q0 : 0 ≤ q := (sq_nonneg _).trans hq
  have qV : 2 ^ 40 * q < V := by linarith
  have uV : (2 ^ 20 * (r - s)) ^ 2 < V := by nlinarith
  have pos : 0 < V - (2 ^ 20 * (r - s)) ^ 2 := by linarith
  simp only [rangeOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at rg
  have r1 : (l : ℝ) ≤ 2 ^ 20 * (r - s) := by
    rcases rg.1 with e | ⟨e1, e2⟩
    · have : 10000 * ((l : ℝ) + S + 2) ≤ lo * 1048576 := by exact_mod_cast e
      have : (lo : ℝ) / 10000 * 1048576 ≤ r * 1048576 := by linarith
      linarith
    · have e1 : (l : ℝ) ≤ 0 := by exact_mod_cast e1
      have e2 : (V : ℝ) ≤ l * l := by exact_mod_cast e2
      nlinarith
  have r2 : 2 ^ 20 * (r - s) < h := by
    rcases rg.2 with e | ⟨e1, e2⟩
    · have : (hi : ℝ) * 1048576 < 10000 * (h + S) := by exact_mod_cast e
      linarith
    · have e1 : (0 : ℝ) ≤ h := by exact_mod_cast e1
      have e2 : (V : ℝ) ≤ h * h := by exact_mod_cast e2
      nlinarith
  have P := coverC_sound hg hc hV (by omega) hs0 (u := r - s) (w := 64 * (2 ^ 40 * (q - (r - s) ^ 2)) / (V - (2 ^ 20 * (r - s)) ^ 2)) (t := q - (r - s) ^ 2)
    (by linarith) hs1.le hs2 (div_mul_cancel₀ _ pos.ne') t 0 64 l h cv r1 r2
    (by rw [Nat.cast_zero]; exact div_nonneg (by linarith) pos.le)
    (by rw [div_lt_iff₀ pos]; push_cast; linarith) L hL (by
      rw [show (r - s) ^ 2 + (q - (r - s) ^ 2) = q by ring, le_div_iff₀ two_pos, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
      nlinarith)
  rw [show (r - s) ^ 2 + (q - (r - s) ^ 2) = q by ring, show s + (r - s) = r by ring] at P
  exact P

end T25.Ref.Cert
#print axioms T25.Ref.Cert.slotC_sound
