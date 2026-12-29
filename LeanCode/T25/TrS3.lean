import T25.TrF
import T25.CellRegS

namespace T25.Ref.Cell.Tr
open Finset CAP T25.Pd

variable {R : Rg} {l a b nu : ℕ} {C : Cs}

/-! ### The matrix of the traces -/

theorem cnd2 (p : Bool) {x y N : ℕ} (hx : x < N) (hy : y < N) : cond p x y < N := by cases p; exacts [hy, hx]
theorem cnd3 (e : ℕ) : cond (Nat.blt e 147573952589676412928) e 2417851639229258349412352 < 2 ^ 82 := by
  rcases h : Nat.blt e 147573952589676412928 with _ | _
  · rw [Bool.cond_false]; norm_num
  · rw [Bool.cond_true]
    have h : e + 1 ≤ 147573952589676412928 := Nat.le_of_ble_eq_true h
    exact lt_of_lt_of_le (Nat.lt_of_succ_le h) (by norm_num)
theorem en_le (b0 : ℕ) (hb : b0 < 2 ^ 82) (s t : Fe) : en b0 s t < 2 ^ 82 := by
  unfold en
  simp only [frcN_eq]
  exact cnd2 _ hb (cnd2 _ (cnd3 _) (by norm_num))

theorem packSum_cons (w m : ℕ) (f : ℕ → ℕ) : packSum w (m + 1) f = f 0 + packSum w m (fun j => f (j + 1)) * 2 ^ w := by
  rw [packSum_succ, Nat.mul_comm]

/-- The lanes of the matrix of a list. -/
noncomputable def Qm (m : ℕ) (fs : List Fe) (d : Fe) (i j : ℕ) : ℕ :=
  if i < j then en 73786976294838206464 (fs.getD i d) (fs.getD j d) else if i = j then en (110680464442257309696 - m) (fs.getD i d) (fs.getD i d) else 0
theorem Qm_lt (m : ℕ) (fs : List Fe) (d : Fe) (i j : ℕ) : Qm m fs d i j < 2 ^ 82 := by
  unfold Qm
  split_ifs
  · exact en_le _ (by norm_num) _ _
  · exact en_le _ (lt_of_le_of_lt (Nat.sub_le _ _) (by norm_num)) _ _
  · positivity

theorem row_eq (s d : Fe) (fs : List Fe) : row s fs = packSum 82 fs.length fun j => en 73786976294838206464 s (fs.getD j d) := by
  induction fs with
  | nil => rfl
  | cons t fs ih =>
    change Nat.add (en 73786976294838206464 s t) (Nat.shiftLeft (row s fs) 82) = _
    rw [List.length_cons, packSum_cons, na, sl, ih]
    simp only [List.getD_cons_zero, List.getD_cons_succ]

theorem mat_eq (m : ℕ) (d : Fe) (fs : List Fe) : mat m fs = packSum (82 * m) fs.length fun i => packSum 82 fs.length (Qm m fs d i) := by
  induction fs with
  | nil => rfl
  | cons s fs ih =>
    change Nat.add (Nat.add (en (Nat.sub 110680464442257309696 m) s s) (Nat.shiftLeft (row s fs) 82)) (Nat.shiftLeft (mat m fs) (Nat.mul 82 (Nat.add m 1))) = _
    have r (i : ℕ) : packSum 82 (fs.length + 1) (Qm m (s :: fs) d (i + 1)) = packSum 82 fs.length (Qm m fs d i) * 2 ^ 82 := by
      rw [packSum_cons]
      have z : Qm m (s :: fs) d (i + 1) 0 = 0 := by unfold Qm; rw [if_neg (by omega), if_neg (by omega)]
      rw [z, Nat.zero_add]
      refine congrArg (· * 2 ^ 82) (packSum_congr _ _ fun j _ => ?_)
      unfold Qm
      simp only [List.getD_cons_succ, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
    have r0 : packSum 82 (fs.length + 1) (Qm m (s :: fs) d 0) = en (110680464442257309696 - m) s s + row s fs * 2 ^ 82 := by
      rw [packSum_cons, row_eq s d]
      refine congrArg₂ (· + ·) ?_ (congrArg (· * 2 ^ 82) (packSum_congr _ _ fun j _ => ?_))
      · unfold Qm; rw [if_neg (Nat.lt_irrefl 0), if_pos rfl]; simp only [List.getD_cons_zero]
      · unfold Qm; rw [if_pos (Nat.succ_pos j)]; simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [List.length_cons, packSum_cons, r0]
    simp only [r]
    rw [na, na, sl, sl, ns, ih, nm, na, show 82 * (m + 1) = 82 + 82 * m by ring, pow_add]
    refine congrArg₂ (· + ·) rfl ?_
    rw [packSum, packSum, sum_mul, sum_mul]
    exact sum_congr rfl fun i _ => by ring

theorem len_eq (fs : List Fe) : len fs = fs.length := by
  induction fs with
  | nil => rfl
  | cons s fs ih => change Nat.add (len fs) 1 = _; rw [ih]; rfl

theorem tr_symm (R : RegR) (W : ℕ) (s t : S) : Lift.tr (phi R) (NR W) s t = Lift.tr (phi R) (NR W) t s := by
  unfold Lift.tr
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun c _ => sum_congr rfl fun c' _ => by rw [NR_symm]; ring

theorem rounded_matrix {m : ℕ} {M : Fin m → Fin m → ℝ} {A : ℕ} (hp : pd (par m) A = true)
    (hr : ∀ s t : Fin m, |(if s = t then (32 * 2 ^ 60 - m : ℝ) else 0) - ent (par m) A s t - 2 ^ 60 * M s t| ≤ 1)
    (v : Fin m → ℝ) : ∑ s, ∑ t, v s * v t * M s t ≤ 32 * ∑ i, (v i) ^ 2 := by
  have pos : 0 ≤ ∑ s : Fin m, ∑ t : Fin m, v s * v t * ent (par m) A s t := by
    have u := pd_sound hp fun i : ℕ => if h : i < m then v ⟨i, h⟩ else 0
    have h0 := (by positivity : (0 : ℝ) ≤ 2 ^ (par m).e * ∑ i ∈ range (par m).n, (if h : i < m then v ⟨i, h⟩ else 0) ^ 2).trans u
    change 0 ≤ ∑ i ∈ range m, ∑ j ∈ range m, _ at h0
    rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range m, ((ent (par m) A i j : ℤ) : ℝ) * (if h : i < m then v ⟨i, h⟩ else 0) * (if h : j < m then v ⟨j, h⟩ else 0)) m] at h0
    refine h0.trans (le_of_eq (sum_congr rfl fun i _ => ?_))
    rw [← Fin.sum_univ_eq_sum_range (fun j => ((ent (par m) A i j : ℤ) : ℝ) * (if h : (i : ℕ) < m then v ⟨i, h⟩ else 0) * (if h : j < m then v ⟨j, h⟩ else 0)) m]
    refine sum_congr rfl fun j _ => ?_
    rw [dif_pos i.isLt, dif_pos j.isLt]; ring
  have step (s t : Fin m) : v s * v t * (2 ^ 60 * M s t) + v s * v t * ent (par m) A s t ≤
      (if s = t then (32 * 2 ^ 60 - m) * (v s) ^ 2 else 0) + ((v s) ^ 2 + (v t) ^ 2) / 2 := by
    have hh := abs_mul (v s * v t) ((if s = t then (32 * 2 ^ 60 - m : ℝ) else 0) - ent (par m) A s t - 2 ^ 60 * M s t)
    have bd := (mul_le_mul_of_nonneg_left (hr s t) (abs_nonneg (v s * v t)))
    rw [← hh, mul_one] at bd
    have a := (abs_le.mp bd).1
    rw [abs_mul] at a
    have b := sq_nonneg (|v s| - |v t|)
    rw [sub_sq, sq_abs, sq_abs] at b
    split_ifs at a ⊢ with he
    · subst t; nlinarith only [a, b]
    · nlinarith only [a, b]
  have H := sum_le_sum (s := univ) fun s _ => sum_le_sum (s := univ) fun t _ => step s t
  have move : ∀ s t, v s * v t * (2 ^ 60 * M s t) = 2 ^ 60 * (v s * v t * M s t) := fun _ _ => by ring
  simp only [move, sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, if_true, div_eq_mul_inv, add_mul,
    sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, ← sum_mul] at H
  linarith only [H, pos]

end T25.Ref.Cell.Tr
