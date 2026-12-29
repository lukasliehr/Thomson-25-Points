module
public import T25.LaneListK
public import T25.FinQ1D
/-! Finished lanes: the lanes that the table Q1 does not exclude have to be on the list of the class. Definitions only. -/
@[expose] public noncomputable section
namespace T25.Lane
/-- one bit in every lane that the test of finished hulls with table Q1 leaves open, for pools with at most `2 ^ 9` lanes -/
def left1 (k : Nat) (F : GL) : Nat := Nat.land (Nat.shiftRight (Hl.finQ1 0 F.ff) 1) (ones k)
theorem and_l {a b : Bool} (h : and a b = true) : a = true := by cases a <;> first | rfl | exact h
theorem and_r {a b : Bool} (h : and a b = true) : b = true := by cases a <;> first | exact h | exact absurd h Bool.false_ne_true
end T25.Lane
