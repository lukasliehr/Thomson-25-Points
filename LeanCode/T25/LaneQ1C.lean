import T25.LaneQ1CK
import T25.LaneQ1
import T25.FinQ1C
/-! # The test of finished lanes with the table Q1C and a list
A finished lane that is the hull of a minimizer survives the table Q1. So only the survivors have to be on the list of the class. -/
set_option Elab.async false
noncomputable section
namespace T25.Lane
open T25.Hull27 CaseGeometry

theorem left1C_ok (h07 : Known) {T : Atlas} (hT : Hl.Rl T) {k l : ℕ} {F : T25.Lane.GL} (hk : k ≤ 11) (hl : l < 2 ^ k) (H : Fin T (vf F.ff l)) : (left1C k F).testBit (32 * l) = true := by
  have a := Hl.finQ1C_ok h07 0 hk hl hT H
  rw [ln_bit] at a
  have b := ln_bit (ones k) l 0
  rw [ln_ones, if_pos hl] at b
  show (Nat.shiftRight (Hl.finQ1C 0 F.ff) 1 &&& ones k).testBit (32 * l) = true
  rw [Nat.testBit_and, show Nat.shiftRight (Hl.finQ1C 0 F.ff) 1 = Hl.finQ1C 0 F.ff >>> 1 from rfl, Nat.testBit_shiftRight, Nat.add_comm 1, Bool.and_eq_true]
  constructor
  · rw [← Bool.true_and (Nat.testBit _ _)]; exact a
  · rw [← Bool.true_and (Nat.testBit _ _)]; exact b.symm.trans (by decide)
end T25.Lane
#print axioms T25.Lane.left1C_ok
