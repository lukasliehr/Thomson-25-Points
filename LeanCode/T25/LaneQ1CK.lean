module
public import T25.LaneListK
public import T25.FinQ1CD
/-! Finished lanes: the lanes that the table Q1C does not exclude have to be on the list of the class. Definitions only. -/
@[expose] public noncomputable section
namespace T25.Lane
/-- one bit in every lane that the test of finished hulls with table Q1C leaves open, for pools with at most `2 ^ 11` lanes -/
def left1C (k : Nat) (F : GL) : Nat := Nat.land (Nat.shiftRight (Hl.finQ1C 0 F.ff) 1) (ones k)
end T25.Lane
