module

public import T25.TrK

/-! # A ball that is excluded by one region with the same centre (`Init` only)

The gauge rows are computed from the centre, so the centre `c` (75 lanes of 22 bits) is the only table. Meaning: `T25/BallOne.lean`. -/

@[expose] public section
namespace T25.Ref.Cell.One1
open CAP T25.Pd

/-- Rows `e_k × c_i` of the gauge, lanes as in the centre. -/
noncomputable def ga0 (c i : Nat) : Nat → Nat := fun j => cond (Nat.beq j 0) 2097152 (cond (Nat.beq j 1) (Nat.sub 4194304 (slot 22 c (Nat.add (Nat.mul 3 i) 2))) (slot 22 c (Nat.add (Nat.mul 3 i) 1)))
noncomputable def ga1 (c i : Nat) : Nat → Nat := fun j => cond (Nat.beq j 0) (slot 22 c (Nat.add (Nat.mul 3 i) 2)) (cond (Nat.beq j 1) 2097152 (Nat.sub 4194304 (slot 22 c (Nat.mul 3 i))))
noncomputable def ga2 (c i : Nat) : Nat → Nat := fun j => cond (Nat.beq j 0) (Nat.sub 4194304 (slot 22 c (Nat.add (Nat.mul 3 i) 1))) (cond (Nat.beq j 1) (slot 22 c (Nat.mul 3 i)) 2097152)
noncomputable def pk3 (g : Nat → Nat → Nat) : Nat := sm (fun i => Nat.shiftLeft (sm (fun j => Nat.shiftLeft (g i j) (Nat.mul 22 j)) 3) (Nat.mul 66 i)) 25

/-- The zero of a functional: `2 ^ 47` in three lanes of 48 bits. -/
def mid : Nat := 11150372599265351184849116268633715013320704
/-- No comparison with a table. -/
noncomputable def noT (c q : Nat) : Tbl := ⟨c, q, 0, 0, 0, 0, Nat.mul 2097152 (ones 22 75)⟩

/-- The exclusion: the multipliers `ta` of the inequality of the centre, `t` of the squares of the gauge, `t0` of the ball. -/
noncomputable def oneK (R : Rg) (c q ta t t0 : Nat) : Bool :=
  and (Nat.blt t 1099511627776) (envK [pk3 (ga0 c), pk3 (ga1 c), pk3 (ga2 c)] fun E =>
    nxt E (noT c q) R c q mid mid ⟨0, Nat.add t (Nat.add (Nat.shiftLeft t 40) (Nat.shiftLeft t 80)), t0, 0, 0, ta, 0, 0, 0⟩)
end T25.Ref.Cell.One1
