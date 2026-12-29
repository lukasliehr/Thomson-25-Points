module

public import T25.BallOneK

/-! # A ball that is led into a smaller ball by one region with the same centre (`Init` only). Meaning: `T25/BallStep.lean`. -/

@[expose] public section
namespace T25.Ref.Cell.One1
open CAP T25.Pd

/-- The step from the ball `c, q` to the ball `c', q'`: multipliers `ta` of the inequality of the centre, `t` of the squares of the gauge, `la` of the target. -/
noncomputable def stpK (R : Rg) (c q ta t la c' q' : Nat) : Bool :=
  and (Nat.blt t 1099511627776) (envK [pk3 (ga0 c), pk3 (ga1 c), pk3 (ga2 c)] fun E =>
    nxt E (noT c q) R c q mid mid ⟨0, Nat.add t (Nat.add (Nat.shiftLeft t 40) (Nat.shiftLeft t 80)), 0, 0, 0, ta, la, c', q'⟩)
end T25.Ref.Cell.One1
