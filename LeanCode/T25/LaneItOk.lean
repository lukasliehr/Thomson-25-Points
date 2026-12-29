import T25.LaneIt
import T25.LaneIo
/-! `itU` is the iteration `ioS` of the proof. -/
set_option maxRecDepth 100000
namespace T25.Lane
theorem itU_ok (Ct : ℕ → Tab) (k O it : Nat) (P Z A : FL) (F : T25.Lane.GL) : itU Ct k O it P Z A F = ioS Ct k O it P Z A F := by
  cases P; cases Z; cases A; cases F
  exact (iu_eq O k (Nat.shiftLeft 32 k) (Ct k) (Nat.shiftLeft 32 (Nat.mod it k)) (Nat.shiftLeft 32 (Nat.mod (Nat.add it 3) k)) (Nat.shiftLeft 32 (Nat.mod (Nat.add it 6) k)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
    (congrArg (It.io O) (stepG_eq O k (Nat.shiftLeft 32 k) (Ct k) _ _ _ _ _ _ _))
end T25.Lane
