module
public import T25.LaneMove
/-! The test of finished hulls in lanes, part 1: the program. Definitions only.
A lane holds the rows of a finished hull (labels 1..25, bit y of row x: x and y are neighbours). The program gives every vertex one of nine labels by a rule, walks through the
cliques x < y < z, looks up the lower bound of every face type and adds. If the sum is large enough, the hull is not a hull of a minimizer (T25/RuleNine.lean).
Nothing has to be proved about the rule. -/
@[expose] public noncomputable section
namespace T25.Lane
set_option linter.unusedVariables false
/-- the table of face types (key = 1 + k0 + 36 k1 + 1296 k2 with k = 4 label + colour behind, value / 8 in the upper half), threshold, weights of the labels, the rule -/
structure FTab where
  C : Tab
  b : Nat
  w : Nat → Nat
  rl : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat

/-! ## labels -/
/-- union of the rows `r a, .., r (a + n - 1)` chosen by `Y` -/
def sF (O : Nat) (r : Nat → Nat) (Y a n : Nat) : Nat := Nat.rec 0 (fun j s => Nat.lor s (Nat.land (r (Nat.add a j)) (sp O (Nat.add a j) Y))) n
/-- bit-sliced sums: 1 for the neighbours in `l0`, 2 for those in `l1` -/
def sumQ (O : Nat) (q : Nat → Nat) (l1 l0 : Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat) (n : Nat) : Nat → Nat → Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat) f (fun j ih c0 c1 c2 c3 c4 =>
    (fun A => (fun t1 => (fun t2 => (fun t3 => (fun t4 =>
      (fun c0 c1 c2 c3 c4 B => (fun s2 => (fun s3 => (fun s4 => ih c0 (Nat.xor c1 B) (Nat.xor c2 s2) (Nat.xor c3 s3) (Nat.xor c4 s4)) (Nat.land c3 s3)) (Nat.land c2 s2)) (Nat.land c1 B))
        (Nat.xor c0 A) (Nat.xor c1 t1) (Nat.xor c2 t2) (Nat.xor c3 t3) (Nat.xor c4 t4) (Nat.land (q (Nat.succ j)) (sp O (Nat.succ j) l1)))
      (Nat.land c3 t3)) (Nat.land c2 t2)) (Nat.land c1 t1)) (Nat.land c0 A)) (Nat.land (q (Nat.succ j)) (sp O (Nat.succ j) l0))) n
/-- the four bits of 4 * label, from the planes -/
def dgt (O : Nat) (p : Nat → Nat) (x : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight (p 0) x) O) 2) (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight (p 1) x) O) 3)
    (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight (p 2) x) O) 4) (Nat.shiftLeft (Nat.land (Nat.shiftRight (p 3) x) O) 5)))
/-- the vertices with the label `r + 1`, for `r < 8` -/
def lbl (O : Nat) (p : Nat → Nat) (r : Nat) : Nat :=
  Nat.rec (dif (dif (p 0) (p 1)) (p 2)) (fun r _ => Nat.rec (dif (dif (p 1) (p 0)) (p 2)) (fun r _ => Nat.rec (dif (Nat.land (p 1) (p 0)) (p 2)) (fun r _ =>
    Nat.rec (dif (dif (p 2) (p 1)) (p 0)) (fun r _ => Nat.rec (dif (Nat.land (p 2) (p 0)) (p 1)) (fun r _ => Nat.rec (dif (Nat.land (p 2) (p 1)) (p 0)) (fun r _ =>
      Nat.rec (Nat.land (Nat.land (p 2) (p 1)) (p 0)) (fun r _ => p 3) r) r) r) r) r) r) r
def wgt (O : Nat) (p w : Nat → Nat) (b n : Nat) : Nat := Nat.rec (Nat.mul b O) (fun r s => Nat.add s (Nat.mul (w (Nat.succ r)) (pc O (lbl O p r)))) n

/-! ## the queue of requests -/
def putQ (O H K : Nat) (f : Nat → Nat → Nat) : Nat := (fun m => f (Nat.lor H (dif K m)) (Nat.land K m)) (nz O H)
def pushQ (O a b c d K : Nat) (f : Nat → Nat → Nat → Nat → Nat) : Nat :=
  putQ O a K fun a K => putQ O b K fun b K => putQ O c K fun c K => putQ O d K fun d _ => f a b c d
/-- value of an answer -/
def valQ (O r : Nat) : Nat := Nat.add (Nat.mul 33554432 O) (Nat.mul 8 (Nat.land (Nat.shiftRight r 16) (Nat.mul 65535 O)))
/-- one pass of the look-up for the first places of the queue -/
def lookQ (O k B : Nat) (C : Tab) (a b c d S : Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat) : Nat :=
  (fun rq => (fun r => (fun g => putQ O (dif a g) b fun a b => putQ O b c fun b c => putQ O c d fun c d => f a b c d (Nat.land (Nat.add S (Nat.land g (valQ O r))) (Nat.mul 2147483647 O)))
    (dif rq (nz O (Nat.land (Nat.xor r a) (Nat.mul 65535 O))))) (look O k B C rq a).1) (nz O a)
def ctQ (O X : Nat) : Nat := Nat.mod (fl O X) 4294967295
def iteN (b : Bool) (t e : Nat) : Nat := Bool.rec e t b
/-- the request `K` enters, after passes of the look-up while more than `m` lanes have no place -/
def feed (O m : Nat) (L : Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Nat → Nat) → Nat) (K : Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat) (n : Nat) : Nat → Nat → Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat) (fun a b c d S => pushQ O a b c d K fun a b c d => f a b c d S)
    (fun _ ih a b c d S => iteN (Nat.ble (ctQ O (Nat.land (nz O d) K)) m) (pushQ O a b c d K fun a b c d => f a b c d S) (L a b c d S ih)) n
def drain (O m : Nat) (L : Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Nat → Nat) → Nat) (f : Nat → Nat) (n : Nat) : Nat → Nat → Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat) (fun a b c d S => f S) (fun _ ih a b c d S => iteN (Nat.ble (ctQ O a) m) (f S) (L a b c d S ih)) n

/-! ## the walk through the cliques -/
/-- smaller first -/
def srt (O a b : Nat) (f : Nat → Nat → Nat) : Nat := (fun e => f (Nat.xor a e) (Nat.xor b e)) (Nat.land (Nat.xor a b) (sp O 31 (Nat.sub (Nat.lor a (Nat.mul 2147483648 O)) b)))
def key3 (O a b c : Nat) : Nat := srt O a b fun a b => srt O b c fun b c => srt O a b fun a b => Nat.add (Nat.add a O) (Nat.add (Nat.mul 36 b) (Nat.mul 1296 c))
/-- 4 * label (or 0) and the colour bits of the vertex behind -/
def kO (O L u1 u0 : Nat) : Nat := Nat.lor L (Nat.lor (Nat.shiftLeft (fl O u1) 1) (fl O u0))
/-- the key of the clique `x y z` from the rows of `y` and `z` with their labels -/
def keyF (O L a1 a0 b1 b0 y z Qy Qz : Nat) : Nat :=
  (fun yz => key3 O (kO O L (Nat.land yz a1) (Nat.land yz a0)) (kO O (Nat.land (Nat.shiftRight Qy 24) (Nat.mul 60 O)) (dif (Nat.land Qz b1) y) (dif (Nat.land Qz b0) y))
    (kO O (Nat.land (Nat.shiftRight Qz 24) (Nat.mul 60 O)) (dif (Nat.land Qy b1) z) (dif (Nat.land Qy b0) z))) (Nat.land Qy Qz)
/-- one clique with the least vertex `x` in every lane: `P` = vertices `y` that are not finished, `K` = vertices `z` already taken for the lowest `y` -/
def oneF (O x : Nat) (Q : Nat → Nat) (N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : Nat :=
  (fun y => (fun Qy => (fun Z => (fun r => (fun z => (fun g Qz => f (dif P (dif y g)) (Nat.land (Nat.lor K z) g) (Nat.land (keyF O L a1 a0 b1 b0 y z Qy Qz) (nz O z)))
    (nz O r) (sF O Q z (Nat.add x 2) (Nat.sub 24 x))) (Nat.xor Z r)) (rst O Z))
    (dif (Nat.land Qy N) (Nat.lor K (Nat.sub (Nat.lor (Nat.shiftLeft y 1) (Nat.mul 2147483648 O)) O)))) (sF O Q y (Nat.add x 1) (Nat.sub 25 x))) (lwb O P)
/-- all cliques with the least vertex `x`; `E` takes a request -/
def loopF (S1 : Nat → Nat → (Nat → Nat → Nat → Nat) → Nat) (E : Nat → (Nat → Nat → Nat → Nat → Nat → Nat) → Nat → Nat → Nat → Nat → Nat → Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat) (n : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (fun P K => f)
    (fun _ ih P K a b c d S => iteN (Nat.beq P 0) (f a b c d S) (S1 P K fun P K e => E e (fun a b c d S => ih P K a b c d S) a b c d S)) n
/-- vertices above `x` -/
def abv (O x : Nat) : Nat := Nat.mul (Nat.sub 67108864 (Nat.shiftLeft 2 x)) O
/-- the vertices `y` with a larger common neighbour -/
def actF (O x : Nat) (q : Nat → Nat) (N : Nat) : Nat := Nat.land N (sF O (fun i => Nat.land (q i) (Nat.mul (Nat.sub (Nat.shiftLeft 1 i) 1) O)) N (Nat.add x 1) (Nat.sub 25 x))

/-- the whole test: lanes in use whose hull is not excluded -/
def finT (one : Nat → (Nat → Nat) → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat) → Nat)
    (lk : Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Nat → Nat) → Nat) (O m : Nat) (T : FTab) (q0 : Nat → Nat) (l1 l0 u : Nat) : Nat :=
  (fun q => sumQ O q l1 l0 (fun c0 c1 c2 c3 c4 => (fun p3 => (fun p =>
      (fun Q C1 C0 => Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat)
          (drain O m lk (fun S => Nat.land (sp O 1 u) (nt O (sp O 31 (Nat.sub (Nat.lor S (Nat.mul 2147483648 O)) (wgt O p T.w T.b 8))))) 60)
          (fun i ih => (fun x => (fun N L n1 n0 b1 b0 => loopF (one x Q N L n1 n0 b1 b0) (fun K f => feed O m lk K f 20) ih 8 (actF O x q N) 0)
            (Nat.land (q x) (abv O x)) (dgt O p x) (Nat.land C1 (Nat.mul (Nat.sub 4294967295 (Nat.shiftLeft 1 x)) O)) (Nat.land C0 (Nat.mul (Nat.sub 4294967295 (Nat.shiftLeft 1 x)) O))
            (Nat.land C1 (q x)) (Nat.land C0 (q x))) (Nat.succ i)) 23 0 0 0 0 0)
        (fun x => Nat.lor (q x) (Nat.shiftLeft (dgt O p x) 24)) (Nat.lor (p 3) (p 2)) (Nat.lor (p 3) (Nat.lor (Nat.land (p 2) (Nat.land (p 1) (p 0))) (dif (Nat.lor (p 1) (p 0)) (p 2)))))
      (fun i => Nat.rec (dif (Nat.land (T.rl O l1 l0 c4 c3 c2 c1 c0 0) (Nat.mul 67108862 O)) p3) (fun i _ => Nat.rec (dif (Nat.land (T.rl O l1 l0 c4 c3 c2 c1 c0 1) (Nat.mul 67108862 O)) p3) (fun i _ =>
        Nat.rec (dif (Nat.land (T.rl O l1 l0 c4 c3 c2 c1 c0 2) (Nat.mul 67108862 O)) p3) (fun i _ => p3) i) i) i))
      (Nat.land (T.rl O l1 l0 c4 c3 c2 c1 c0 3) (Nat.mul 67108862 O))) 25 0 0 0 0 0)
    (fun x => Nat.land (q0 x) (Nat.mul 67108862 O))
def fin (k m : Nat) (T : FTab) (F : FF) : Nat := finT (oneF (ones k)) (lookQ (ones k) k (Nat.shiftLeft 32 k) T.C) (ones k) m T F.q F.l1 F.l0 F.u
end T25.Lane
