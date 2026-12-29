module
public import T25.FinLaneU
public import T25.LaneListK
/-! The test of finished hulls with GIVEN labels: the program. Definitions only.
A pool is a list `R` of at most 512 rows (`rowAt`: 25 words with 32 bits, bit `y` of the word `x - 1`: the labels `x` and `y` are neighbours) and the four planes of the labels
(lane = place of the row in the list). The program is `finV`; only the rule for the labels is replaced by the four numbers. Nothing has to be proved about the labels. -/
@[expose] public noncomputable section
namespace T25.Lane.Hl
open T25.Gen
set_option linter.unusedVariables false
/-- the word `l` of every row, one after the other -/
def hornK (l : Nat) (L : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun X _ ih => Nat.add (Nat.land (Nat.shiftRight X (Nat.mul 32 l)) 4294967295) (Nat.shiftLeft ih 32)) L
/-- the lanes in use -/
def usedK (L : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.add 67108862 (Nat.shiftLeft ih 32)) L
def lenK (L : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) L
/-- the labels are data -/
def givR (p0 p1 p2 p3 O l1 l0 c4 c3 c2 c1 c0 i : Nat) : Nat := nthL [p0, p1, p2, p3] i
/-- the words `0 .. n - 1` in front of `acc` -/
def wordsK (R : List Nat) (n : Nat) (f : List Nat → Nat) : List Nat → Nat :=
  Nat.rec (motive := fun _ => List Nat → Nat) f (fun i ih acc => frc (hornK i R) fun q => ih (q :: acc)) n
/-- **the test**: 0 = every row of the list is excluded -/
def finG (T : FTab) (m : Nat) (R : List Nat) (p0 p1 p2 p3 : Nat) : Nat :=
  frc (usedK R) fun u => wordsK R 25 (fun q => finV 9 m ⟨T.C, T.b, T.w, givR p0 p1 p2 p3⟩ ⟨nthL (0 :: q), 0, 0, 0, 0, 0, u⟩) []

/-! ## rows chosen from blocks -/
/-- the rows `i < n` of the block `B` with a bit in `G`, in front of `acc` -/
def selK (B G n : Nat) (f : List Nat → Bool) : List Nat → Bool :=
  Nat.rec (motive := fun _ => List Nat → Bool) f (fun i ih acc => ite' (Nat.beq (Nat.land (Nat.shiftRight G i) 1) 1) (frc (rowAt B i) fun r => ih (r :: acc)) (ih acc)) n
def selA (f : List Nat → Bool) (L : List (Nat × Nat)) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) f (fun p _ ih acc => selK p.1 p.2 256 ih acc) L
/-- the pool of the rows chosen by `L` = [(block, mask), ..]: at most 512 rows, all of them excluded -/
def poolG (T : FTab) (m : Nat) (L : List (Nat × Nat)) (p0 p1 p2 p3 : Nat) : Bool :=
  selA (fun R => and (Nat.ble (lenK R) 512) (Nat.beq (finG T m R p0 p1 p2 p3) 0)) L []
end T25.Lane.Hl
