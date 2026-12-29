module
public import T25.LaneRootsK
/-! The first state of a root of degree 8, checked: label 1 = the vertex of degree 8 (letter 7), labels 2 .. 9 = its neighbours in cyclic order, with the degrees `rt`;
the eight faces around it are there, nothing else. `b` = the prices of the root, 32 bits for each table. Definitions only; the meaning is proved in T25/LaneRoot8.lean. -/
@[expose] public noncomputable section
namespace T25.Lane.Eight
/-- the rows (`y ∈ row x`: the face on the left of `x → y` is there) and the columns -/
def rowQ : List Nat := [0, 1020, 514, 6, 10, 18, 34, 66, 130, 258, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def rowT : List Nat := [0, 1020, 10, 18, 34, 66, 130, 258, 514, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
/-- how many of the labels 1 .. 9 have the degree `4 + h` (the root counts as 7) -/
def cn9 (l1 l0 h : Nat) : Nat := cn8 l1 l0 h + (Nat.beq (dgr l1 l0 9) h).toNat
/-- the price of the root, table `j` -/
def bk (b j : Nat) : Nat := b / 2 ^ (32 * j) % 2 ^ 32
/-- what is left of the budget `j` (units of two) covers it, together with the root itself -/
def budB (W : GenW.Cls) (b j rem : Nat) : Bool :=
  and (Nat.ble (Nat.succ rem) 32768) (Nat.ble (2147483647 - W.c / 2 ^ (32 * j) % 2 ^ 32) (2 * rem + 1 + bk b j))
def rootB (W : GenW.Cls) (N : List Nat) (b : Nat) (rt : List Nat) (S : PL) : Bool :=
  and (Nat.beq rt.length 8) (
  and (and (and (eqR S.q rowQ 0) (eqR S.t rowT 0)) (and (and (Nat.beq S.o1 1020) (Nat.beq S.o2 0)) (and (Nat.beq S.l2 1022) (Nat.beq S.u 1022))))
  (and (and (and (and (Nat.beq S.k2 2) (Nat.beq S.k1 1022)) (and (Nat.beq S.k0 1022) (Nat.beq S.p 0))) (and (and (Nat.beq S.a 0) (Nat.beq S.b 0)) (and (and (Nat.beq S.na 0) (Nat.beq S.nb 0)) (Nat.beq S.x 0))))
  (and (and (and (Nat.beq (Nat.land S.l1 1022) S.l1) (Nat.beq (Nat.land S.l0 1022) S.l0)) (and (Nat.beq (dgr S.l1 S.l0 1) 3) (eqR (fun i => 4 + dgr S.l1 S.l0 i) rt 2)))
  (and (and (Nat.ble (Nat.succ S.qq) 2147483648) (and (and (Nat.beq (S.qq % 256 + cn9 S.l1 S.l0 0) (N.getD 0 0)) (Nat.beq (S.qq / 256 % 256 + cn9 S.l1 S.l0 1) (N.getD 1 0)))
      (and (Nat.beq (S.qq / 65536 % 256 + cn9 S.l1 S.l0 2) (N.getD 2 0)) (Nat.beq (S.qq / 16777216 % 256 + cn9 S.l1 S.l0 3) (N.getD 3 0)))))
    (and (budB W b 0 (S.b0 % 65536)) (and (budB W b 1 (S.b0 / 65536)) (budB W b 2 S.b1)))))))
/-- a start pool with one root per lane; `B` = the prices of the roots -/
def rootsL (W : GenW.Cls) (N : List Nat) (S : PL) (R : List (List Nat)) : List Nat → Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Nat → Bool) (fun _ _ => true) (fun rt _ ih B i => and (rootB W N (B.headD 0) rt (vwK S i)) (ih B.tail (Nat.succ i))) R
def rootsB (W : GenW.Cls) (N : List Nat) (R : List (List Nat)) (B : List Nat) (S : PL) : Bool :=
  and (rootsL W N S R B 0) ((fun B => and (rowsB S B 25) (restB S B)) (Nat.shiftLeft 1 (Nat.mul 32 R.length)))
end T25.Lane.Eight
