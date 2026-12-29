import T25.LaneQ1K
import T25.LaneList
import T25.LaneClass
import T25.FinQ1
/-! # The test of finished lanes with the table Q1 and a list
A finished lane that is the hull of a minimizer survives the table Q1. So only the survivors have to be on the list of the class. -/
set_option Elab.async false
noncomputable section
namespace T25.Lane
open T25.Hull27 CaseGeometry
/-- what the test uses: `T` is the hull of a minimizer or its mirror image, and it is not on the list -/
def PrQ (HH nH : ℕ) (T : Atlas) : Prop := Hl.Rl T ∧ Gen.NoFit HH nH T
theorem holdsQ (HH nH a b : ℕ) : Holds (PrQ HH nH) HH nH a b := fun Y hY A _ _ _ _ e no => ⟨⟨Y, hY, A, e⟩, no⟩

theorem left1_ok (h07 : Known) {T : Atlas} (hT : Hl.Rl T) {k l : ℕ} {F : T25.Lane.GL} (hk : k ≤ 9) (hl : l < 2 ^ k) (H : Fin T (vf F.ff l)) : (left1 k F).testBit (32 * l) = true := by
  have a := Hl.finQ1_ok h07 0 hk hl hT H
  rw [ln_bit] at a
  have b := ln_bit (ones k) l 0
  rw [ln_ones, if_pos hl] at b
  show (Nat.shiftRight (Hl.finQ1 0 F.ff) 1 &&& ones k).testBit (32 * l) = true
  rw [Nat.testBit_and, show Nat.shiftRight (Hl.finQ1 0 F.ff) 1 = Hl.finQ1 0 F.ff >>> 1 from rfl, Nat.testBit_shiftRight, Nat.add_comm 1, Bool.and_eq_true]
  constructor
  · rw [← Bool.true_and (Nat.testBit _ _)]; exact a
  · rw [← Bool.true_and (Nat.testBit _ _)]; exact b.symm.trans (by decide)
end T25.Lane
#print axioms T25.Lane.left1_ok
#print axioms T25.Lane.holdsQ
