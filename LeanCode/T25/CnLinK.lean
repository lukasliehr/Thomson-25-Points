module

public import T25.BallStartK
public import T25.CnK

/-! The linear form of a comparison is a sum of the inequalities of copies (`Init` only). -/

@[expose] public section
namespace T25.Start
open CAP T25.Ref.Cert

/-- A copy: the rounded points with the factor `2 ^ 20`, the number of its power, the multiplier with the factor `2 ^ 12`. -/
structure Cp where
  C : Nat
  Q : Nat
  l : Nat

/-- The coefficient `r` of the sum, with the factor `2 ^ 32`. -/
noncomputable def linR (c : Nat) (L : List Cp) (r : Nat) : Int :=
  List.rec (motive := fun _ => Int) 0 (fun k _ ih => Int.add (Int.mul (Int.ofNat (Nat.mul 2 k.l)) (Int.sub (lz k.C r) (lz c r))) ih) L
/-- The square of the distance to a copy, with the factor `2 ^ 40`. -/
noncomputable def cpW (c C : Nat) : Nat := ssq (fun r => Int.sub (lz C r) (lz c r)) 75
/-- The sum of the constants with the factor `2 ^ 52`, without the powers of the copies. -/
noncomputable def cpA (c q : Nat) (L : List Cp) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun k _ ih => Nat.add (Nat.mul k.l (frcN (cpW c k.C) fun W => Nat.add (Nat.add W q) (Nat.add 16777217 (Nat.div W 65536)))) ih) L
noncomputable def cpB (L : List Cp) : Nat := List.rec (motive := fun _ => Nat) 0 (fun k _ ih => Nat.add (Nat.mul k.l k.Q) ih) L
/-- The form `E` is the sum of the copies, and its bound is `cc / 2 ^ 20`. -/
noncomputable def linK (S : SD) (E : Nat) (L : List Cp) (cc : Nat) : Bool :=
  and (al (fun r => decide (dec 37 37 E r = linR S.c L r)) 75)
    (and (Nat.ble (Nat.add S.dn 5) 262144) (Nat.ble (cpA S.c S.q L) (Nat.add (Nat.mul cc 4294967296) (cpB L))))
end T25.Start
