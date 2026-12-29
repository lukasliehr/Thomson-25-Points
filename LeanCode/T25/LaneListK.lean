module
public import T25.LaneLoop
public import T25.GenBlkK
/-! Finished lanes, part 2: lanes that the test does not exclude are looked up in the list of the class. Definitions only.
`S k F` = one bit (bit 0) in every lane that has to be on the list. Such lanes are taken one by one: the 25 rows are packed into one number `G` (bit `32 (x - 1) + y`: `x` and `y` are neighbours),
a table gives candidates `j`, and `G` is compared with the row number `j` of the list. Nothing has to be proved about the table. That the rows of the list belong to the hulls of
the class is checked once (`sameB`). -/
@[expose] public noncomputable section
namespace T25.Lane
open T25.Gen
set_option linter.unusedVariables false
def stpD (ih : Nat → Nat → Bool) (F M : Nat) : Bool :=
  frc (Nat.land F 255) fun a => frc (Nat.land (Nat.shiftRight F 8) 255) fun b => frc (Nat.land (Nat.shiftRight F 16) 255) fun c =>
    and (lab1 a) (and (lab1 b) (and (lab1 c) (dart1 a b (dart1 b c (dart1 c a (ih (Nat.shiftRight F 24)))) M)))
/-- the darts of a hull code are different, and they are the bits of `G` -/
def dartsG (G n : Nat) : Nat → Nat → Bool := Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ M => Nat.beq M G) (fun _ ih => stpD ih) n
def stpF (a b c : Nat) (ih : Nat → Bool) (F : Nat) : Bool :=
  frc (Nat.land F 255) fun x => frc (Nat.land (Nat.shiftRight F 8) 255) fun y => frc (Nat.land (Nat.shiftRight F 16) 255) fun z =>
    ite' (or (and (Nat.beq x b) (and (Nat.beq y a) (not (Nat.beq z c)))) (or (and (Nat.beq y b) (and (Nat.beq z a) (not (Nat.beq x c)))) (and (Nat.beq z b) (and (Nat.beq x a) (not (Nat.beq y c))))))
      true (ih (Nat.shiftRight F 24))
/-- a face with the dart `b a` whose third vertex is not `c` -/
def fineG (a b c n : Nat) : Nat → Bool := Nat.rec (motive := fun _ => Nat → Bool) (fun _ => false) (fun _ ih => stpF a b c ih) n
/-- the hull code `F` has the rows `G` -/
def sameG (G F : Nat) : Bool := and (dartsG (Nat.shiftLeft G 32) 46 F 0) (fineG (Nat.land F 255) (Nat.land (Nat.shiftRight F 8) 255) (Nat.land (Nat.shiftRight F 16) 255) 46 F)
/-- the rows `i` of a block: 25 numbers with 32 bits -/
def rowAt (B i : Nat) : Nat := Nat.land (Nat.shiftRight B (Nat.mul 800 i)) (Nat.pred (Nat.shiftLeft 1 800))
/-- the first `c` rows of the block `B` belong to the hulls of the block `H`. This is checked once for a class, not in the units. -/
def sameB (B H c : Nat) : Bool := Nat.rec (motive := fun _ => Bool) true (fun i ih => and (sameG (rowAt B i) (hullAt H i)) ih) c

/-- list of a class: rows in blocks of 256, their number, and a table with 256 fields in each row: at `G % p` there are up to `m` numbers `j + 1` with 24 bits -/
structure Lst where
  G : Tr
  n : Nat
  p : Nat
  ix : Tr
  m : Nat
def Lst.row (L : Lst) (j : Nat) : Nat := rowAt (L.G.get (Nat.shiftRight j 8)) (Nat.land j 255)
def Lst.try (L : Lst) (G m : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => false) (fun _ ih c => ite' (Nat.beq c 0) false
    (frc (Nat.pred (Nat.land c 16777215)) fun j => ite' (and (Nat.ble (Nat.succ j) L.n) (Nat.beq (L.row j) G)) true (frc (Nat.shiftRight c 24) ih))) m
def Lst.has (L : Lst) (G : Nat) : Bool := frc (Nat.mod G L.p) fun q =>
  frc (Nat.land (Nat.shiftRight (L.ix.get (Nat.shiftRight q 8)) (Nat.mul (Nat.land q 255) (Nat.mul 24 L.m))) (Nat.pred (Nat.shiftLeft 1 (Nat.mul 24 L.m)))) (L.try G L.m)
/-- the rows of the lane `l` as one number, row `x` from the bit `32 (x - 1)` on -/
def rowG (F : GL) (l : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat) 0 (fun X _ ih => Nat.add (Nat.land (Nat.shiftRight X (Nat.mul 32 l)) 4294967295) (Nat.shiftLeft ih 32))
    [F.q1, F.q2, F.q3, F.q4, F.q5, F.q6, F.q7, F.q8, F.q9, F.q10, F.q11, F.q12, F.q13, F.q14, F.q15, F.q16, F.q17, F.q18, F.q19, F.q20, F.q21, F.q22, F.q23, F.q24, F.q25])
/-- the lowest lane that is not 0 -/
def low (k : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun X l => l) (fun j ih X l => frc (Nat.land X (Nat.pred (Nat.shiftLeft 1 (Nat.shiftLeft 32 j)))) fun lo =>
    ite' (Nat.beq lo 0) (frc (Nat.shiftRight X (Nat.shiftLeft 32 j)) fun X => frc (Nat.add l (Nat.shiftLeft 1 j)) fun l => ih X l) (ih lo l)) k
/-- take the lanes of `u` one by one; 0 = all of them are on the list -/
def allL (L : Lst) (k : Nat) (F : GL) (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun u => u) (fun _ ih u => ite' (Nat.beq u 0) 0
    (frc (low k u 0) fun l => frc (rowG F l) fun G => ite' (L.has G) (frc (dif u (Nat.shiftLeft 1 (Nat.mul 32 l))) ih) 1)) n
/-- the test of finished lanes: the lanes `S k F` are on the list `L` -/
def tstL (S : Nat → GL → Nat) (L : Lst) (k : Nat) (F : GL) : Nat := frc (S k F) (allL L k F (Nat.shiftLeft 1 k))
/-- all lanes in use have to be on the list -/
def every (k : Nat) (F : GL) : Nat := Nat.land (Nat.shiftRight F.u 1) (ones k)
end T25.Lane
