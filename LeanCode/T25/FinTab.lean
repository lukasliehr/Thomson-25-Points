import T25.FinTabK
import T25.FinLaneOk
import T25.LaneTab
import T25.HullCertEnt
/-! Meaning of the checks of the table of the test of finished hulls: `TabOk` for the lane tables, and every value is a lower bound (`Gives`). -/
noncomputable section
namespace T25.Lane.Hl
open T25.HC9 T25.HC1 T25.Hull27
open T25.Gen (force force_eq)
/-- value / 8 of a key -/
def wA (A κ : Nat) : Nat := fd 16 A κ
theorem wA_lt (A κ : Nat) : wA A κ < 2 ^ 16 := fd_lt 16 A κ
theorem wA_eq (A κ : Nat) : Nat.land (Nat.shiftRight A (Nat.mul 16 κ)) 65535 = wA A κ := by
  show (A >>> (16 * κ)) &&& (2 ^ 16 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]; rfl
theorem leafF_ok {A a b : Nat} (h : leafF A a b = true) (h0 : a % 2 ^ 16 ≠ 0) : (a, b) = gv (wA A) (a % 2 ^ 16) := by
  unfold leafF at h
  simp only [force_eq, wA_eq] at h
  rw [show Nat.land a 65535 = a % 2 ^ 16 from by show a &&& (2 ^ 16 - 1) = _; exact Nat.and_two_pow_sub_one_eq_mod a 16] at h
  generalize a % 2 ^ 16 = x at *
  rw [show Nat.beq x 0 = false from by rw [Bool.eq_false_iff]; exact fun q => h0 (Nat.eq_of_beq_eq_true q)] at h
  have h : and _ _ = true := h
  obtain ⟨h1, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp h
  have w0 : wA A x ≠ 0 := fun e => by rw [e] at h1; cases h1
  unfold gv; rw [if_neg w0, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3]; rfl
theorem entF_ok {A k : Nat} {e : Nat × Nat} (h : entF A k e = true) : Ok k e.1 ∧ Ok k e.2 ∧ ∀ c, c < 2 ^ k → ln e.1 c % 2 ^ 16 ≠ 0 → (ln e.1 c, ln e.2 c) = gv (wA A) (ln e.1 c % 2 ^ 16) := by
  unfold entF at h; simp only [force_eq] at h
  obtain ⟨h1, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h2, h⟩ := Bool.and_eq_true_iff.mp h
  have o : ∀ {X : Nat}, Nat.beq (Nat.shiftRight X (Nat.shiftLeft 32 k)) 0 = true → Ok k X := fun {X} q => by
    have q := Nat.eq_of_beq_eq_true q
    rw [show Nat.shiftRight X (Nat.shiftLeft 32 k) = X / 2 ^ (32 * 2 ^ k) by rw [show Nat.shiftLeft 32 k = 32 * 2 ^ k from Nat.shiftLeft_eq 32 k]; exact Nat.shiftRight_eq_div_pow _ _] at q
    exact (Nat.div_eq_zero_iff.mp q).resolve_left (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _))
  exact ⟨o h1, o h2, fun c hc h0 => leafF_ok (spl_ok k (o h1) (o h2) h c hc) h0⟩
/-- all rows of a lane table -/
theorem tabF_ok {A k : Nat} {C : Tab} (h : ∀ e ∈ C.e, entF A k e = true) : TabOk k C (gv (wA A)) := fun e he => entF_ok (h e he)

/-! ## the records -/
theorem mx_eq (a b : Nat) : mx a b = max a b := by
  unfold mx
  rcases Nat.lt_or_ge b a with h | h
  · rw [show Nat.ble a b = false from by rw [Bool.eq_false_iff]; exact fun q => absurd (Nat.ble_eq.mp q) (by omega), Nat.max_eq_left (Nat.le_of_lt h)]
  · rw [show Nat.ble a b = true from Nat.ble_eq.mpr h, Nat.max_eq_right h]
theorem gk_eq (a b c : Nat) (K : Nat → Bool) : gk a b c K = K (k3 a b c) := by
  unfold gk k3; simp only [force_eq, mn_eq, mx_eq]
  congr 1
  show 1 + (min (min a b) (min (max a b) c) + (36 * max (min a b) (min (max a b) c) + 1296 * max (max a b) c)) = _
  omega
variable {C : Dat} {DT h0 B : ℕ}
/-- the values in `acc` are lower bounds -/
def Good8 (C : Dat) (DT h0 acc : ℕ) : Prop := ∀ κ, wA acc κ ≠ 0 → ∃ d0 d1 d2, d0 < 36 ∧ d1 < 36 ∧ d2 < 36 ∧ k3 d0 d1 d2 = κ ∧ Gives C DT h0 (nm d0) (nm d1) (nm d2) (8 * wA acc κ)
theorem good8_zero : Good8 C DT h0 0 := fun κ h => absurd (fd_zero 16 κ) h
theorem dqk_ok {q : ℕ} (h : dqk DT q = true) : dq q < 36 ∧ T25.HC9.qk DT (nm (dq q)) = q := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have h1 := Nat.ble_eq.mp h1
  have h2 := Nat.eq_of_beq_eq_true h2
  have hb : Nat.land (Nat.shiftRight q 2) 3 < 4 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have e : nm (dq q) = Nat.add (Nat.shiftRight q 4) (Nat.mul 16 (Nat.land (Nat.shiftRight q 2) 3)) := by
    unfold nm dq
    generalize Nat.land (Nat.shiftRight q 2) 3 = b at *; generalize Nat.shiftRight q 4 = a at *
    show (4 * a + b) / 4 + 16 * ((4 * a + b) % 4) = a + 16 * b
    omega
  refine ⟨?_, by rw [e]; exact h2⟩
  unfold dq
  generalize Nat.land (Nat.shiftRight q 2) 3 = b at *; generalize Nat.shiftRight q 4 = a at *
  show 4 * a + b < 36; omega
theorem stA_ok {j acc : ℕ} {K : ℕ → Bool} (hb : Base C (typ B j)) (G : Good8 C DT h0 acc) (h : stA B DT h0 j acc K = true) : ∃ acc', Good8 C DT h0 acc' ∧ K acc' = true := by
  unfold stA at h; simp only [force_eq, gk_eq, wA_eq] at h
  obtain ⟨g, -⟩ := hb.good6
  generalize typ B j = r at *
  obtain ⟨a0, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨a1, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨a2, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨a3, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨a4, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨a5, h⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨_, ?_, h⟩
  obtain ⟨b0, c0⟩ := dqk_ok a0; obtain ⟨b1, c1⟩ := dqk_ok a1; obtain ⟨b2, c2⟩ := dqk_ok a2
  have a3 := Nat.ble_eq.mp a3; have a4 := Nat.ble_eq.mp a4; have a5 := Nat.eq_of_beq_eq_true a5
  have e8 : Nat.shiftRight (Nat.sub (mn7 r) h0) 3 = (mn7 r - h0) / 8 := Nat.shiftRight_eq_div_pow _ 3
  rw [e8] at a4 ⊢
  -- the bound of the record
  have gi : Gives C DT h0 (nm (dq (qa r 16))) (nm (dq (qa r 56))) (nm (dq (qa r 96))) (8 * ((mn7 r - h0) / 8)) := by
    refine ⟨ttt (vg r 120 152 184 216 248 280 312) (mn7 r), by rw [c0, c1, c2]; exact good_ttt g _, fun l0 l1 l2 => ?_⟩
    have le : h0 + 8 * ((mn7 r - h0) / 8) ≤ mn7 r := by omega
    refine le_trans le ?_
    unfold mn7; simp only [mn_eq]
    cases l0 <;> cases l1 <;> cases l2 <;> simp [ttt, vg]
  generalize (mn7 r - h0) / 8 = w at *
  generalize hκ : k3 (dq (qa r 16)) (dq (qa r 56)) (dq (qa r 96)) = κ at *
  have new : ∀ i, wA (Nat.lor acc (Nat.shiftLeft w (Nat.mul 16 κ))) i = if i = κ then w else wA acc i := fun i => by
    unfold wA at a5 ⊢
    rw [show Nat.lor acc (Nat.shiftLeft w (Nat.mul 16 κ)) = acc ||| w <<< (16 * κ) from rfl, fd_lor, fd_up]
    have w16 : w < 2 ^ (16 * 1) := by omega
    by_cases q : i = κ
    · subst q; rw [if_pos rfl, if_pos (Nat.le_refl i), a5, Nat.zero_or, Nat.sub_self, fd_at_zero]; exact Nat.mod_eq_of_lt (by omega)
    · rw [if_neg q]; split
      · rw [fd_of_lt w16 (by omega), Nat.or_zero]
      · exact Nat.or_zero _
  intro i hi
  rw [new] at hi ⊢
  by_cases q : i = κ
  · subst q; rw [if_pos rfl]; exact ⟨_, _, _, b0, b1, b2, hκ, gi⟩
  · rw [if_neg q] at hi ⊢; exact G i hi
theorem lopA_ok {nB : ℕ} (hb : ∀ i < nB, Base C (typ B i)) {K : ℕ → Bool} : ∀ n j acc, j + n ≤ nB → Good8 C DT h0 acc → lopA B DT h0 n j acc K = true → ∃ acc', Good8 C DT h0 acc' ∧ K acc' = true
  | 0, _, acc, _, G, h => ⟨acc, G, h⟩
  | n + 1, j, acc, hj, G, h => by
    obtain ⟨acc', G', h'⟩ := stA_ok (hb j (by omega)) G (show stA B DT h0 j acc (fun acc => force (Nat.add j 1) fun j => lopA B DT h0 n j acc K) = true from h)
    rw [force_eq] at h'
    exact lopA_ok hb n (j + 1) acc' (by omega) G' h'
/-- one part of the records: from `A` to `A'` -/
theorem part_ok {nB n j A A' : ℕ} (hb : ∀ i < nB, Base C (typ B i)) (hj : j + n ≤ nB) (G : Good8 C DT h0 A) (h : lopA B DT h0 n j A (fun a => Nat.beq a A') = true) : Good8 C DT h0 A' := by
  obtain ⟨a, G, e⟩ := lopA_ok hb n j A hj G h
  rw [← Nat.eq_of_beq_eq_true e]; exact G
end T25.Lane.Hl
#print axioms T25.Lane.Hl.part_ok
#print axioms T25.Lane.Hl.tabF_ok
