import T25.TrS2
import T25.TrS3

/-! # The trace test of a region is sound: `sqK .. = true → SqOk ..` -/

namespace T25.Ref.Cell.Tr
open Finset CAP T25.Pd

variable {R : Rg} {l a b nu : ℕ} {C : Cs}

/-- **The trace test is sound.** -/
theorem sqK_sound {W m : ℕ} (h : sqK R l a b nu W m = true) : SqOk R l a b nu C := by
  unfold sqK at h
  obtain ⟨h1, h2⟩ := bt h
  rw [frcN_eq, frcN_eq, frcN_eq, pns_eq] at h2
  obtain ⟨fs, ss, e, g1, g2, -, g4⟩ := all_ex (R := R) (l := l) (a := a) (b := b) (nu := nu) (C := C) W 25 le_rfl
    (fun fs => and (Nat.beq (len fs) m) (pd (par m) (mat m fs))) [] [] .nil List.nodup_nil (by simp)
  rw [e] at h2
  obtain ⟨k1, k2⟩ := bt h2
  have k1 : fs.length = m := by rw [← len_eq]; exact Nat.eq_of_beq_eq_true k1
  have k3 : ss.length = m := g1.length_eq.trans k1
  have m0 : m ≤ 625 := by
    rw [← k3]; exact g2.length_le_card.trans (by simp [S])
  let d : Fe := ⟨0, 0, 0, 0, 0, 0⟩
  let sg (i : Fin m) : S := ss.get ⟨i, by rw [k3]; exact i.isLt⟩
  let fg (i : Fin m) : Fe := fs.get ⟨i, by rw [k1]; exact i.isLt⟩
  have rg (i : Fin m) : Rep (rgR R l a b nu C) W (sg i) (fg i) := g1.get _ _
  have gd (i : Fin m) : fs.getD i d = fg i := by
    simp [fg, List.getD_eq_getElem?_getD, k1]
  have lane (i j : ℕ) (hi : i < m) (hj : j < m) : slot 82 (mat m fs) (m * i + j) = Qm m fs d i j := by
    rw [mat_eq m d, k1]; exact two_slot hi hj fun a _ b _ => Qm_lt m fs d a b
  have small (i j : ℕ) (hi : i < m) (hj : j < m) : Qm m fs d i j < 2 ^ 67 := by
    rw [← lane i j hi hj]
    exact pd_lane k2 (show m * i + j < m * m from by
      calc m * i + j < m * i + m := by omega
        _ = m * (i + 1) := by ring
        _ ≤ m * m := Nat.mul_le_mul_left _ hi)
  have up (s t : Fin m) (hst : s ≤ t) : |(if s = t then (32 * 2 ^ 60 - m : ℝ) else 0) - ent (par m) (mat m fs) s t -
      2 ^ 60 * Lift.tr (phi (rgR R l a b nu C)) (NR W) (sg s) (sg t)| ≤ 1 := by
    have le : (s : ℕ) ≤ t := hst
    have sm := small s t s.isLt t.isLt
    have en1 : (ent (par m) (mat m fs) s t : ℝ) = (Qm m fs d s t : ℝ) - 2 ^ 66 := by
      change (((slot 82 (mat m fs) (m * min (s : ℕ) t + max (s : ℕ) t) : ℕ) : ℤ) - 2 ^ 66 : ℤ) = (_ : ℝ)
      rw [min_eq_left le, max_eq_right le, lane s t s.isLt t.isLt]; push_cast; ring
    rw [en1]
    rcases eq_or_lt_of_le hst with e | lt
    · subst e
      have q : Qm m fs d s s = en (110680464442257309696 - m) (fg s) (fg s) := by unfold Qm; rw [if_neg (by omega), if_pos rfl, gd]
      rw [q] at sm ⊢
      have := en_sound (rg s) (rg s) (sm.trans (by norm_num))
      rw [if_pos rfl]
      rw [Nat.cast_sub (m0.trans (by norm_num))] at this
      refine le_trans (le_of_eq (congrArg _ ?_)) this
      push_cast; ring
    · have lt' : (s : ℕ) < t := lt
      have q : Qm m fs d s t = en 73786976294838206464 (fg s) (fg t) := by unfold Qm; rw [if_pos lt', gd, gd]
      rw [q] at sm ⊢
      have := en_sound (rg s) (rg t) (sm.trans (by norm_num))
      rw [if_neg lt.ne]
      refine le_trans (le_of_eq (congrArg _ ?_)) this
      push_cast; ring
  have full (s t : Fin m) : |(if s = t then (32 * 2 ^ 60 - m : ℝ) else 0) - ent (par m) (mat m fs) s t -
      2 ^ 60 * Lift.tr (phi (rgR R l a b nu C)) (NR W) (sg s) (sg t)| ≤ 1 := by
    rcases le_total s t with h | h
    · exact up s t h
    · have := up t s h
      have e1 : ent (par m) (mat m fs) t s = ent (par m) (mat m fs) s t := by unfold ent; rw [min_comm, max_comm]
      rw [e1, tr_symm] at this
      have c : (if s = t then (32 * 2 ^ 60 - m : ℝ) else 0) = if t = s then (32 * 2 ^ 60 - m : ℝ) else 0 := by
        by_cases q : s = t
        · rw [if_pos q, if_pos q.symm]
        · rw [if_neg q, if_neg (Ne.symm q)]
      rw [c]; exact this
  intro dd k
  have hh := Lift.lift (fun i : Fin m => phi (rgR R l a b nu C) (sg i)) (NR W) (energyM R.M) (energyM_hom R.M)
    (C := 1) (Γ := 32) (by norm_num) (by norm_num) (blk_le h1) (rounded_matrix k2 full) (flat dd)
  have inj : Function.Injective sg := fun i j e => by
    have := (List.nodup_iff_injective_get.mp g2) e
    exact Fin.ext (Fin.mk.inj_iff.mp this)
  have sum : ∑ i : Fin m, (Lift.zf (phi (rgR R l a b nu C)) (flat dd) (sg i)) ^ 2 = (rgR R l a b nu C).sq dd := by
    rw [← feature_sum, ← sum_image (s := univ) (g := sg) (f := fun s => (Lift.zf (phi (rgR R l a b nu C)) (flat dd) s) ^ 2) fun i _ j _ e => inj e]
    refine sum_subset (subset_univ _) fun s _ hs => ?_
    have ns : s ∉ ss := by
      intro h
      obtain ⟨n, hn⟩ := List.mem_iff_get.mp h
      exact hs (mem_image.mpr ⟨⟨n, by rw [← k3]; exact n.isLt⟩, mem_univ _, hn⟩)
    rw [feature_eq]
    by_cases o : s.1 ≤ s.2
    · obtain ⟨lt, z⟩ := g4 s o s.2.isLt ns
      have z' : (rgR R l a b nu C).l s.1 s.2 = 0 := by change (slot 48 l (ix s.1 s.2) : ℝ) / 2 ^ 40 = 0; rw [z]; simp
      rw [if_neg lt.ne, if_pos lt, z']; simp [zp]
    · rw [if_neg fun e => o (le_of_eq e), if_neg fun e => o e.le]; norm_num
  change 1 ^ 2 * (∑ i : Fin m, (Lift.zf (phi (rgR R l a b nu C)) (flat dd) (sg i)) ^ 2) ≤ _ at hh
  rw [sum, norm_flat, energyM_flat R.M dd k, show Tr.mzM R.M = Cell.mzM R.M from rfl] at hh
  linarith only [hh]

end T25.Ref.Cell.Tr
