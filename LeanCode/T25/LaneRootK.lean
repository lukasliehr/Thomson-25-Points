module
public import T25.LaneMove
public import T25.GenWKernel
/-! The first state of a root, checked: label 1 = the root (degree 7), labels 2 .. 8 = its neighbours in cyclic order, with the degrees `rt`;
the seven faces around the root are there, nothing else. Definitions only; the meaning is proved in T25/LaneRoot.lean. -/
@[expose] public noncomputable section
namespace T25.Lane
/-- the rows (`y ∈ row x`: the face on the left of `x → y` is there) and the columns -/
def rowQ : List Nat := [0, 508, 258, 6, 10, 18, 34, 66, 130, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def rowT : List Nat := [0, 508, 10, 18, 34, 66, 130, 258, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def eqR (f : Nat → Nat) (l : List Nat) : Nat → Bool := List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun a _ ih i => and (Nat.beq (f i) a) (ih (Nat.succ i))) l
/-- degree of the label `i`, less 4 -/
def dgr (l1 l0 i : Nat) : Nat := 2 * (Nat.testBit l1 i).toNat + (Nat.testBit l0 i).toNat
/-- how many of the labels 1 .. 8 have the degree `4 + h` -/
def cn8 (l1 l0 h : Nat) : Nat := (Nat.beq (dgr l1 l0 1) h).toNat + (Nat.beq (dgr l1 l0 2) h).toNat + (Nat.beq (dgr l1 l0 3) h).toNat + (Nat.beq (dgr l1 l0 4) h).toNat +
  (Nat.beq (dgr l1 l0 5) h).toNat + (Nat.beq (dgr l1 l0 6) h).toNat + (Nat.beq (dgr l1 l0 7) h).toNat + (Nat.beq (dgr l1 l0 8) h).toNat
/-- value `j` of the root's table for the word `rt` -/
def t0V (W : GenW.Cls) (rt : List Nat) (j : Nat) : Nat :=
  (fun i => W.t0.get (7 % 4 + 4 * 3 + 16 * (i / 3125)) / 2 ^ (128 * (i % 3125) + 32 * j) % 65536) (rt.foldl (fun a p => p - 3 + 5 * a) 0)
/-- what is left of the budget `j` (units of two) covers it, together with the root itself -/
def budB (W : GenW.Cls) (rt : List Nat) (j rem : Nat) : Bool :=
  and (Nat.ble (Nat.succ rem) 32768) (Nat.ble (2147483647 - W.c / 2 ^ (32 * j) % 2 ^ 32) (2 * rem + 1 + t0V W rt j))
def rootB (W : GenW.Cls) (N rt : List Nat) (S : PL) : Bool :=
  and (and (and (eqR S.q rowQ 0) (eqR S.t rowT 0)) (and (and (Nat.beq S.o1 508) (Nat.beq S.o2 0)) (and (Nat.beq S.l2 510) (Nat.beq S.u 510))))
  (and (and (and (and (Nat.beq S.k2 2) (Nat.beq S.k1 510)) (and (Nat.beq S.k0 510) (Nat.beq S.p 0))) (and (and (Nat.beq S.a 0) (Nat.beq S.b 0)) (and (and (Nat.beq S.na 0) (Nat.beq S.nb 0)) (Nat.beq S.x 0))))
  (and (and (and (Nat.beq (Nat.land S.l1 510) S.l1) (Nat.beq (Nat.land S.l0 510) S.l0)) (and (Nat.beq (dgr S.l1 S.l0 1) 3) (eqR (fun i => 4 + dgr S.l1 S.l0 i) rt 2)))
  (and (and (Nat.ble (Nat.succ S.qq) 2147483648) (and (and (Nat.beq (S.qq % 256 + cn8 S.l1 S.l0 0) (N.getD 0 0)) (Nat.beq (S.qq / 256 % 256 + cn8 S.l1 S.l0 1) (N.getD 1 0)))
      (and (Nat.beq (S.qq / 65536 % 256 + cn8 S.l1 S.l0 2) (N.getD 2 0)) (Nat.beq (S.qq / 16777216 % 256 + cn8 S.l1 S.l0 3) (N.getD 3 0)))))
    (and (budB W rt 0 (S.b0 % 65536)) (and (budB W rt 1 (S.b0 / 65536)) (budB W rt 2 S.b1))))))
end T25.Lane
