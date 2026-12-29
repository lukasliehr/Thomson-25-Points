module

public import T25.CellRegSK

/-! The scalar part of a region in pieces (`Init` only): one kernel evaluation of all 300 classes holds several GB of intermediate numbers. Meaning: `T25/CellRegP.lean`. -/

@[expose] public section
namespace T25.Ref.Cell
open CAP

/-- The head and the charges of the points. -/
noncomputable def rgH (R : Rg) (nu : Nat) (C : Cs) : Bool :=
  and (and (Nat.ble R.m 1024) (Nat.ble (Nat.shiftLeft R.q 25) (Nat.mul C.E C.E))) (al (ndK R nu C) 25)
/-- The pairs `j < i` with `u ≤ i < u + n`. -/
noncomputable def rgP (K : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) (R : Rg) (l a b : Nat) (C : Cs) (u n : Nat) : Bool :=
  al (fun k => frcN (Nat.add u k) fun i => al (prK K R l a b C i) i) n
end T25.Ref.Cell
