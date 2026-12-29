import T25.LaneRoots8
import T25.LaneList
import T25.FinLaneOk
import T25.EightClose
/-! # Lanes: the last steps of a class with one vertex of degree 8 -/
namespace T25.Lane.Eight
open T25.Hull27 T25.Gen
/-- a mark on bit 1 of a lane, moved to bit 0 -/
theorem te_of {k l X : ℕ} (hl : l < 2 ^ k) (a : (ln X l).testBit 1 = true) : (Nat.land (Nat.shiftRight X 1) (ones k)).testBit (32 * l) = true := by
  rw [ln_bit] at a
  have b := ln_bit (ones k) l 0
  rw [ln_ones, if_pos hl] at b
  show (Nat.shiftRight X 1 &&& ones k).testBit (32 * l) = true
  rw [Nat.testBit_and, show Nat.shiftRight X 1 = X >>> 1 from rfl, Nat.testBit_shiftRight, Nat.add_comm 1, Bool.and_eq_true]
  constructor
  · rw [← Bool.true_and (Nat.testBit _ _)]; exact a
  · rw [← Bool.true_and (Nat.testBit _ _)]; exact b.symm.trans (by decide)
theorem anil {α : Type} {p : α → Prop} : AllL p [] := trivial
theorem acons {α : Type} {p : α → Prop} {a : α} {l : List α} (h : p a) (t : AllL p l) : AllL p (a :: l) := ⟨h, t⟩
/-- the units of a tree of cuts, listed -/
theorem units_of {t : Kd} {n w : ℕ} {l : List (List Cu)} {p : List Cu → Prop} (e : t.paths n w = l) (h : AllL p l) : AllL p (t.paths n w) := e ▸ h
/-- no hull is left: the class is impossible -/
theorem shut_of {HH a b : ℕ} (h : Among8 HH 0 a b) : C8.Shut8 fun x y z => z = 1 ∧ (x, y) = (a, b) := by
  rintro Y hY A h8 ⟨e8, e⟩
  obtain ⟨ea, eb⟩ := Prod.mk.inj e
  obtain ⟨k, hk, -⟩ := h Y hY A h8 e8 ea eb
  exact absurd hk (Nat.not_lt_zero k)
end T25.Lane.Eight
