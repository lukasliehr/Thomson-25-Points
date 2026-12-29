module

public import T25.TwoSide

/-! The test of a node for a block of its rows in `r`. The cost of a row grows with the number of rows in the packed numbers, so blocks save time
and memory. The multipliers of a block are given with the block. -/

@[expose] public section
namespace T25.Two

/-- The test for `b` rows after the first `a` ones and for all intervals of `x`. -/
def nodeBlk (a b : Nat) (mus : List (List (Nat × Nat × Nat))) (D : Node) : Bool :=
  geoOK D && match freeQ D with
  | (Q, ok) => ok && boxesOK D.v D.vx (2 * D.L + 4) D.L D.d (lastN D.rc (D.rl.take a)) ((D.rl.drop a).take b) D.e D.xc D.xl mus Q (scaleP D.E (ballQ D))

end T25.Two
