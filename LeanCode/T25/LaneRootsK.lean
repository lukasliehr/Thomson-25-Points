module
public import T25.LaneRootK
/-! A start pool with one root per lane, checked: lane `i` holds the first state of the root `R[i]` (`rootB`), the other lanes are empty. Definitions only. -/
@[expose] public noncomputable section
namespace T25.Lane
/-- the words of lane `i` -/
def vwK (S : PL) (i : Nat) : PL := S.map fun X => ln X i
def rootsL (W : GenW.Cls) (N : List Nat) (S : PL) (R : List (List Nat)) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun rt _ ih i => and (rootB W N rt (vwK S i)) (ih (Nat.succ i))) R
/-- the rows and columns `0 .. n` are below `B` -/
def rowsB (S : PL) (B n : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) (and (Nat.ble (Nat.succ (S.q 0)) B) (Nat.ble (Nat.succ (S.t 0)) B))
    (fun n ih => and (and (Nat.ble (Nat.succ (S.q (Nat.succ n))) B) (Nat.ble (Nat.succ (S.t (Nat.succ n))) B)) ih) n
def restB (S : PL) (B : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun X _ ih => and (Nat.ble (Nat.succ X) B) ih) [S.o1, S.o2, S.l2, S.l1, S.l0, S.k2, S.k1, S.k0, S.qq, S.u, S.p, S.b0, S.b1, S.a, S.b, S.na, S.nb, S.x]
def rootsB (W : GenW.Cls) (N : List Nat) (R : List (List Nat)) (S : PL) : Bool :=
  and (rootsL W N S R 0) ((fun B => and (rowsB S B 25) (restB S B)) (Nat.shiftLeft 1 (Nat.mul 32 R.length)))
end T25.Lane
