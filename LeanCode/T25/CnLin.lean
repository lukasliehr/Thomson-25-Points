import T25.CnLinK
import T25.CnKind
import T25.BallNear

/-! The linear form of a comparison with copies is bounded by the inequalities of the nearest table. -/

namespace T25.Start
open Finset T25.Ref T25.Ref.Cert
open scoped RealInnerProductSpace

theorem linV_yc (E : ℕ) {r : ℕ} (hr : r < 75) : Cell.yc (linV E) r = ((dec 37 37 E r : ℤ) : ℝ) / 2 ^ 32 := by
  obtain ⟨i, k, rfl⟩ : ∃ (i : Fin 25) (k : Fin 3), r = 3 * i + k := ⟨⟨r / 3, by omega⟩, ⟨r % 3, by omega⟩, by simp; omega⟩
  have e : linV E i k = ((dec 37 37 E (3 * i + k) : ℤ) : ℝ) / 2 ^ 32 := by fin_cases k <;> rfl
  have t : Cell.yc (linV E) (3 * i + k) = linV E i k := by
    have h1 : (3 * (i : ℕ) + k) / 3 = i := by omega
    have h2 : (3 * (i : ℕ) + k) % 3 = k := by omega
    unfold Cell.yc Cell.co
    simp only [h1, h2]
    simp
  rw [t, e]

theorem cp_one {c q C Q l : ℕ} {Y X : Config} (cen : ∑ r ∈ range 75, (Cell.yc X r - (Cell.kz c r : ℝ) / 2 ^ 20) ^ 2 ≤ (1 / 2 ^ 16) ^ 2)
    (hc : Cell.Pwr c q C Q Y) : ∑ r ∈ range 75, ((2 * (l : ℤ) * (Cell.kz C r - Cell.kz c r) : ℤ) : ℝ) / 2 ^ 32 * Cell.yc (Y - X) r ≤
      ((l * (cpW c C + q + (16777217 + cpW c C / 65536)) : ℕ) : ℝ) / 2 ^ 52 - ((l * Q : ℕ) : ℝ) / 2 ^ 52 := by
  have hW : ((cpW c C : ℕ) : ℝ) = ∑ r ∈ range 75, ((Cell.kz C r : ℝ) - Cell.kz c r) ^ 2 := by
    unfold cpW
    rw [ssq_eq]
    refine sum_congr rfl fun r _ => ?_
    change (((Cell.kz C r - Cell.kz c r : ℤ)) : ℝ) ^ 2 = _
    push_cast; rfl
  have dv : ((cpW c C : ℕ) : ℝ) / 65536 ≤ ((cpW c C / 65536 : ℕ) : ℝ) + 1 := by
    have : cpW c C ≤ (cpW c C / 65536 + 1) * 65536 := by omega
    have : ((cpW c C : ℕ) : ℝ) ≤ ((cpW c C / 65536 : ℕ) + 1) * 65536 := by exact_mod_cast this
    linarith
  unfold Cell.Pwr at hc
  have a : ∑ r ∈ range 75, (Cell.yc Y r - (Cell.kz C r : ℝ) / 2 ^ 20) ^ 2 = ∑ r ∈ range 75, (Cell.yc Y r - (Cell.kz c r : ℝ) / 2 ^ 20) ^ 2 +
      ∑ r ∈ range 75, (((Cell.kz C r : ℝ) - Cell.kz c r) ^ 2 / 2 ^ 40 - 2 * (((Cell.kz C r : ℝ) - Cell.kz c r) / 2 ^ 20) * (Cell.yc Y r - (Cell.kz c r : ℝ) / 2 ^ 20)) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun r _ => by ring
  have b : ∑ r ∈ range 75, 2 * (((Cell.kz C r : ℝ) - Cell.kz c r) / 2 ^ 20) * ((Cell.kz c r : ℝ) / 2 ^ 20 - Cell.yc X r) ≤
      ∑ r ∈ range 75, (((Cell.kz C r : ℝ) - Cell.kz c r) ^ 2 / 2 ^ 56 + 2 ^ 16 * (Cell.yc X r - (Cell.kz c r : ℝ) / 2 ^ 20) ^ 2) := by
    refine sum_le_sum fun r _ => ?_
    have := sq_nonneg (((Cell.kz C r : ℝ) - Cell.kz c r) / 2 ^ 28 + 2 ^ 8 * (Cell.yc X r - (Cell.kz c r : ℝ) / 2 ^ 20))
    refine sub_nonneg.mp (this.trans (le_of_eq ?_))
    ring
  have e : ∑ r ∈ range 75, ((2 * (l : ℤ) * (Cell.kz C r - Cell.kz c r) : ℤ) : ℝ) / 2 ^ 32 * Cell.yc (Y - X) r = (l : ℝ) / 2 ^ 12 *
      (∑ r ∈ range 75, 2 * (((Cell.kz C r : ℝ) - Cell.kz c r) / 2 ^ 20) * (Cell.yc Y r - (Cell.kz c r : ℝ) / 2 ^ 20) +
       ∑ r ∈ range 75, 2 * (((Cell.kz C r : ℝ) - Cell.kz c r) / 2 ^ 20) * ((Cell.kz c r : ℝ) / 2 ^ 20 - Cell.yc X r)) := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [yc_sub]; push_cast; ring
  rw [e]
  rw [sum_sub_distrib, ← sum_div, ← hW] at a
  rw [sum_add_distrib, ← sum_div, ← hW, ← mul_sum] at b
  have l0 : (0 : ℝ) ≤ (l : ℝ) / 2 ^ 12 := by positivity
  have key : ∑ r ∈ range 75, 2 * (((Cell.kz C r : ℝ) - Cell.kz c r) / 2 ^ 20) * (Cell.yc Y r - (Cell.kz c r : ℝ) / 2 ^ 20) +
      ∑ r ∈ range 75, 2 * (((Cell.kz C r : ℝ) - Cell.kz c r) / 2 ^ 20) * ((Cell.kz c r : ℝ) / 2 ^ 20 - Cell.yc X r) ≤
      ((cpW c C + q + (16777217 + cpW c C / 65536) : ℕ) : ℝ) / 2 ^ 40 - (Q : ℝ) / 2 ^ 40 := by
    generalize ∑ r ∈ range 75, 2 * (((Cell.kz C r : ℝ) - Cell.kz c r) / 2 ^ 20) * (Cell.yc Y r - (Cell.kz c r : ℝ) / 2 ^ 20) = A at *
    generalize ∑ r ∈ range 75, 2 * (((Cell.kz C r : ℝ) - Cell.kz c r) / 2 ^ 20) * ((Cell.kz c r : ℝ) / 2 ^ 20 - Cell.yc X r) = B at *
    generalize ∑ r ∈ range 75, (Cell.yc X r - (Cell.kz c r : ℝ) / 2 ^ 20) ^ 2 = F at *
    push_cast
    generalize ((cpW c C / 65536 : ℕ) : ℝ) = G at *
    norm_num at *
    linarith
  exact (mul_le_mul_of_nonneg_left key l0).trans (le_of_eq (by push_cast; ring))

theorem cp_sum {c q : ℕ} {Y X : Config} (cen : ∑ r ∈ range 75, (Cell.yc X r - (Cell.kz c r : ℝ) / 2 ^ 20) ^ 2 ≤ (1 / 2 ^ 16) ^ 2) :
    ∀ L : List Cp, (∀ k ∈ L, Cell.Pwr c q k.C k.Q Y) →
      ∑ r ∈ range 75, ((linR c L r : ℤ) : ℝ) / 2 ^ 32 * Cell.yc (Y - X) r ≤ ((cpA c q L : ℕ) : ℝ) / 2 ^ 52 - ((cpB L : ℕ) : ℝ) / 2 ^ 52
  | [], _ => by
    have e : ∀ r, linR c [] r = 0 := fun _ => rfl
    simp only [e]
    change _ ≤ ((0 : ℕ) : ℝ) / 2 ^ 52 - ((0 : ℕ) : ℝ) / 2 ^ 52
    simp
  | k :: L, h => by
    have a := cp_one (l := k.l) cen (h k List.mem_cons_self)
    have b := cp_sum cen L fun k hk => h k (List.mem_cons_of_mem _ hk)
    have e : ∀ r, linR c (k :: L) r = 2 * (k.l : ℤ) * (Cell.kz k.C r - Cell.kz c r) + linR c L r := fun _ => rfl
    have e2 : cpA c q (k :: L) = k.l * (cpW c k.C + q + (16777217 + cpW c k.C / 65536)) + cpA c q L := by
      change Nat.add (Nat.mul k.l (CAP.frcN (cpW c k.C) _)) _ = _
      rw [Cert.frcN_eq]; rfl
    have e3 : cpB (k :: L) = k.l * k.Q + cpB L := rfl
    simp only [e]
    rw [e2, e3]
    have s : ∑ r ∈ range 75, ((2 * (k.l : ℤ) * (Cell.kz k.C r - Cell.kz c r) + linR c L r : ℤ) : ℝ) / 2 ^ 32 * Cell.yc (Y - X) r =
        ∑ r ∈ range 75, ((2 * (k.l : ℤ) * (Cell.kz k.C r - Cell.kz c r) : ℤ) : ℝ) / 2 ^ 32 * Cell.yc (Y - X) r +
        ∑ r ∈ range 75, ((linR c L r : ℤ) : ℝ) / 2 ^ 32 * Cell.yc (Y - X) r := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun r _ => ?_
      rw [Int.cast_add]; ring
    rw [s, Nat.cast_add, Nat.cast_add, add_div, add_div]
    linarith

/-- **The linear form is bounded** for a configuration with the least power. -/
theorem lin_le {D : Dat} {S : SD} {E cc : ℕ} {L : List Cp} {Y : Config} (h : linK S E L cc = true)
    (cen : ∑ r ∈ range 75, (Cell.yc (tabC D) r - (Cell.kz S.c r : ℝ) / 2 ^ 20) ^ 2 ≤ (((S.dn : ℝ) + 5) / 2 ^ 34) ^ 2)
    (hc : ∀ k ∈ L, Cell.Pwr S.c S.q k.C k.Q Y) : linN (linV E) (Y - tabC D) ≤ (cc : ℝ) / 2 ^ 20 := by
  have h1 := bt h
  have h2 := bt h1.2
  have hd : ((S.dn + 5 : ℕ) : ℝ) ≤ (262144 : ℕ) := Nat.cast_le.mpr (nb h2.1)
  have hs : ((cpA S.c S.q L : ℕ) : ℝ) ≤ ((cc * 4294967296 + cpB L : ℕ) : ℝ) := Nat.cast_le.mpr (nb h2.2)
  push_cast at hd hs
  have cen' : ∑ r ∈ range 75, (Cell.yc (tabC D) r - (Cell.kz S.c r : ℝ) / 2 ^ 20) ^ 2 ≤ (1 / 2 ^ 16) ^ 2 :=
    cen.trans (pow_le_pow_left₀ (by positivity) (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith) 2)
  have a := cp_sum cen' L hc
  have e : linN (linV E) (Y - tabC D) = ∑ r ∈ range 75, ((linR S.c L r : ℤ) : ℝ) / 2 ^ 32 * Cell.yc (Y - tabC D) r := by
    unfold linN
    rw [← sum_inner_yc]
    refine sum_congr rfl fun r hr => ?_
    have hr := mem_range.mp hr
    rw [linV_yc E hr, of_decide_eq_true (al_sound h1.1 hr)]
  rw [e]
  refine a.trans ?_
  rw [← sub_div, div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num
  linarith
end T25.Start
#print axioms T25.Start.lin_le
