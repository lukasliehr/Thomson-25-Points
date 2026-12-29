module
public import T25.GenWKernel

/-! # Checks of the tables for a search from a vertex of degree 8 with four plain sums

The lanes are the sums of four certificates `X`, `Y`, `Z`, `U` for the class with one vertex of degree 8 (repeat one of them if there are fewer).
There is one table `t` for all vertices with at most 7 neighbours; the vertex of degree 8 is marked from the beginning, and its
price is in the first bank. The meaning is proved in `T25/GenWEight.lean`. -/

@[expose] public noncomputable section
namespace T25.GenW
open T25.Gen
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight
local infixl:75 " <<' " => Nat.shiftLeft

def word8 (t : Tr) (X Y Z U : Gen.Cls) (l Q k : Nat) : Bool :=
  force (8 *' Q) fun i => force (ent3 X.t l i) fun x => force (ent3 Y.t l i) fun y => force (ent3 Z.t l i) fun z => force (ent3 U.t l i) fun u =>
  or (Nat.blt X.B x) (or (Nat.blt Y.B y) (or (Nat.blt Z.B z) (or (Nat.blt U.B u) (leq4 (ent4 t l i) x (y <<' 32 +' z <<' 64 +' u <<' 96)))))
/-- the table `t` with four lanes is nowhere above the four tables -/
def derOK8 (c : Nat) (t : Tr) (X Y Z U : Gen.Cls) : Bool :=
  and (and (Nat.ble X.B 2147483647) (and (Nat.ble Y.B 2147483647) (and (Nat.ble Z.B 2147483647) (Nat.ble U.B 2147483647))))
    (and (Nat.beq c (budg X.B +' (budg Y.B <<' 32 +' budg Z.B <<' 64 +' budg U.B <<' 96)))
      (and (walk (word8 t X Y Z U 224) 4 0 0) (and (walk (word8 t X Y Z U 232) 5 0 0)
        (and (walk (word8 t X Y Z U 240) 6 0 0) (walk (word8 t X Y Z U 248) 7 0 0)))))
def tabChk8 (t : Tr) : Bool := and (tabH4 t 7 25 312500) (and (tabH4 t 4 1 2500) (and (tabH4 t 5 1 12500) (tabH4 t 6 5 62500)))
/-- one of the tables has more than its budget at the word with 8 letters and the number `b` -/
def over8 (Xs : List Gen.Cls) (b : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun E _ ih => or (Nat.blt E.B (entry E.t 8 b)) ih) Xs
/-- every possible word with 8 letters that no table excludes is a word of the list `R` -/
def cover8 (Xs : List Gen.Cls) (N : List Nat) (R : List (List Nat)) : Bool :=
  and (goodR R 8) (marks 8 16384 R 0 fun M => allw (fun l a b => or (Nat.beq (Nat.land (Nat.shiftRight M a) 1) 1) (or (over8 Xs b) (excess N l))) 8 [] 0 0)
/-- the lanes of the first bank `b` are at most the prices of the root with the word number `P` -/
def bank8 (b : Nat) (X Y Z U : Gen.Cls) (P : Nat) : Bool :=
  and (Nat.blt b (1 <<' 128)) (and (Nat.ble (Nat.mod b 4294967296) (entry X.t 8 P)) (and (Nat.ble (Nat.mod (b >>' 32) 4294967296) (entry Y.t 8 P))
    (and (Nat.ble (Nat.mod (b >>' 64) 4294967296) (entry Z.t 8 P)) (Nat.ble (Nat.mod (b >>' 96) 4294967296) (entry U.t 8 P)))))

end T25.GenW
