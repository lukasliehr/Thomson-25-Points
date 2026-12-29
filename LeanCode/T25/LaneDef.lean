module
/-! Lanes for the pruned search over triangulations, part 1: the operations on lanes, the look-up in a table, the word of a star. Definitions only.
A number holds 32 bits per lane, one lane = one open state of the search. Labels are the bits 1..25. `ones k` = one bit in each of `2 ^ k` lanes. -/
@[expose] public noncomputable section
namespace T25.Lane
set_option linter.unusedVariables false
def ones (k : Nat) : Nat := Nat.rec 1 (fun k o => Nat.lor o (Nat.shiftLeft o (Nat.shiftLeft 32 k))) k
/-- the word of lane `l` -/
def ln (X l : Nat) : Nat := (X >>> (32 * l)) % 2 ^ 32
/-- within the width -/
def Ok (k X : Nat) : Prop := X < 2 ^ (32 * 2 ^ k)
/-- bit 31 is free in every lane -/
def Lo (X : Nat) : Prop := ∀ l, ln X l < 2 ^ 31
/-- every lane is full or empty -/
def Mk (X : Nat) : Prop := ∀ l, ln X l = 0 ∨ ln X l = 2 ^ 32 - 1

/-! ## operations -/
def sp (O i X : Nat) : Nat := Nat.mul 4294967295 (Nat.land (Nat.shiftRight X i) O)
/-- 1 in the lanes with `X ≠ 0`; the bit 31 of `X` is not set -/
def fl (O X : Nat) : Nat := Nat.land (Nat.shiftRight (Nat.add X (Nat.mul 2147483647 O)) 31) O
def nz (O X : Nat) : Nat := Nat.mul 4294967295 (fl O X)
def nt (O X : Nat) : Nat := Nat.xor (Nat.mul 4294967295 O) X
/-- `X` without its lowest element -/
def rst (O X : Nat) : Nat := Nat.land X (Nat.sub (Nat.lor X (Nat.mul 2147483648 O)) O)
def lwb (O X : Nat) : Nat := Nat.xor X (rst O X)
def dif (X Y : Nat) : Nat := Nat.xor X (Nat.land X Y)
/-- `a` where `m`, else `b` -/
def mux (m a b : Nat) : Nat := Nat.xor b (Nat.land (Nat.xor a b) m)
/-- number of elements, sets of at most 31 labels -/
def pc (O X : Nat) : Nat :=
  (fun a => (fun b => (fun c => (fun d => Nat.land (Nat.add d (Nat.shiftRight d 16)) (Nat.mul 63 O)) (Nat.add c (Nat.shiftRight c 8)))
    (Nat.land (Nat.add b (Nat.shiftRight b 4)) (Nat.mul 252645135 O)))
    (Nat.add (Nat.land a (Nat.mul 858993459 O)) (Nat.land (Nat.shiftRight a 2) (Nat.mul 858993459 O))))
    (Nat.sub X (Nat.land (Nat.shiftRight X 1) (Nat.mul 1431655765 O)))
/-- the union of the rows `r x` with `x ∈ Y` -/
def sel (O : Nat) (r : Nat → Nat) (Y : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.land (r (nat_lit 1)) (sp O (nat_lit 1) Y)) (Nat.land (r (nat_lit 2)) (sp O (nat_lit 2) Y))) (Nat.land (r (nat_lit 3)) (sp O (nat_lit 3) Y))) (Nat.land (r (nat_lit 4)) (sp O (nat_lit 4) Y))) (Nat.land (r (nat_lit 5)) (sp O (nat_lit 5) Y))) (Nat.land (r (nat_lit 6)) (sp O (nat_lit 6) Y))) (Nat.land (r (nat_lit 7)) (sp O (nat_lit 7) Y))) (Nat.land (r (nat_lit 8)) (sp O (nat_lit 8) Y))) (Nat.land (r (nat_lit 9)) (sp O (nat_lit 9) Y))) (Nat.land (r (nat_lit 10)) (sp O (nat_lit 10) Y))) (Nat.land (r (nat_lit 11)) (sp O (nat_lit 11) Y))) (Nat.land (r (nat_lit 12)) (sp O (nat_lit 12) Y))) (Nat.land (r (nat_lit 13)) (sp O (nat_lit 13) Y))) (Nat.land (r (nat_lit 14)) (sp O (nat_lit 14) Y))) (Nat.land (r (nat_lit 15)) (sp O (nat_lit 15) Y))) (Nat.land (r (nat_lit 16)) (sp O (nat_lit 16) Y))) (Nat.land (r (nat_lit 17)) (sp O (nat_lit 17) Y))) (Nat.land (r (nat_lit 18)) (sp O (nat_lit 18) Y))) (Nat.land (r (nat_lit 19)) (sp O (nat_lit 19) Y))) (Nat.land (r (nat_lit 20)) (sp O (nat_lit 20) Y))) (Nat.land (r (nat_lit 21)) (sp O (nat_lit 21) Y))) (Nat.land (r (nat_lit 22)) (sp O (nat_lit 22) Y))) (Nat.land (r (nat_lit 23)) (sp O (nat_lit 23) Y))) (Nat.land (r (nat_lit 24)) (sp O (nat_lit 24) Y))) (Nat.land (r (nat_lit 25)) (sp O (nat_lit 25) Y))

/-! ## the word of a star -/
/-- walk around the vertex: the letters of the neighbours, two bits each -/
def lett (O : Nat) (l1 l0 y w : Nat) : Nat := Nat.lor (Nat.shiftLeft w 2) (Nat.lor (Nat.shiftLeft (fl O (Nat.land l1 y)) 1) (fl O (Nat.land l0 y)))
def walkL (O : Nat) (N : Nat → Nat) (l1 l0 : Nat) (n : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun y R w => lett O l1 l0 y w)
    (fun _ ih y R w => (fun ny => ih ny (Nat.xor R ny) (lett O l1 l0 y w)) (Nat.land (sel O N y) R)) n
def walk6 (O : Nat) (N : Nat → Nat) (l1 l0 Nv : Nat) : Nat :=
  (fun y0 => (fun R => (fun y1 => walkL O N l1 l0 5 y1 (Nat.xor R y1) (lett O l1 l0 y0 0)) (lwb O (Nat.land (sel O N y0) R))) (Nat.xor Nv y0)) (lwb O Nv)
/-- the word turned by one letter; `n0`, `n1`: lanes with an even degree, with a degree below 6 -/
def turn (O n0 n1 w : Nat) : Nat :=
  Nat.lor (Nat.land (Nat.shiftLeft w 2) (Nat.mul 16380 O))
    ((fun t => mux n1 (Nat.shiftLeft t 4) t) ((fun t => mux n0 (Nat.shiftLeft t 2) t) (Nat.land (Nat.shiftRight w 12) (Nat.mul 3 O))))
def minl (O a b : Nat) : Nat := mux (sp O 31 (Nat.sub (Nat.lor a (Nat.mul 2147483648 O)) b)) b a
def canL (O n0 n1 : Nat) (n : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun w m => m) (fun _ ih w m => (fun w => ih w (minl O m w)) (turn O n0 n1 w)) n
/-! ## the look-up -/
/-- the table for a width: lane indices, multiplier, shift, entries (key + first value * 2^16, second value + third value * 2^16) -/
structure Tab where
  li : Nat
  mu : Nat
  sf : Nat
  e : List (Nat × Nat)
/-- request: up to `k` stages; the masks of the stages are kept for the way back -/
def reqL (O k B : Nat) (K : Nat → List Nat → Nat × Nat) (n : Nat) : Nat → Nat → List Nat → Nat × Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → Nat × Nat) (fun _ R ms => K R ms)
    (fun _ ih j R ms => (fun mk => (fun b => (fun a => ih (Nat.succ j)
        (Nat.lor a (Nat.land (Nat.lor (Nat.shiftRight b (Nat.shiftLeft 32 j)) (Nat.shiftLeft b (Nat.sub B (Nat.shiftLeft 32 j)))) (nt O (sp O 28 a)))) (mk :: ms))
      (Nat.xor R b)) (Nat.land R mk)) (sp O (Nat.add 16 j) R)) n
def bkt (O R : Nat) (e : List (Nat × Nat)) : Nat × Nat :=
  List.rec (motive := fun _ => Nat × Nat) (0, 0) (fun a _ ih => (fun m => (Nat.lor (Nat.land a.1 m) ih.1, Nat.lor (Nat.land a.2 m) ih.2))
    (nt O (nz O (Nat.land (Nat.xor R a.1) (Nat.mul 65535 O))))) e
def rot (B d X : Nat) : Nat := Nat.lor (Nat.shiftLeft X d) (Nat.shiftRight X (Nat.sub B d))
/-- the way back: the last stage first; `j` = number of stages left -/
def bakL (B : Nat) (ms : List Nat) : Nat → Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat) (fun _ X => X)
    (fun m ms ih j X => (fun j => ih j (Nat.xor X (Nat.land (Nat.xor X (rot B (Nat.shiftLeft 32 j) X)) m))) (Nat.pred j)) ms
/-- one pass of the look-up: `rq` = lanes that ask, `key` = their keys (16 bits, not 0); the answer counts only if its low 16 bits are the key -/
def look (O k B : Nat) (C : Tab) (rq key : Nat) : Nat × Nat :=
  reqL O k B (fun R ms => (fun a => (bakL B ms k a.1, bakL B ms k a.2)) (bkt O R C.e)) k 0
    (Nat.land rq (Nat.lor (Nat.lor key (Nat.mul 268435456 O))
      (Nat.shiftLeft (Nat.land (Nat.sub (Nat.add C.li (Nat.mul (Nat.shiftLeft 1 k) O)) (Nat.land (Nat.shiftRight (Nat.mul C.mu key) C.sf) (Nat.mul (Nat.pred (Nat.shiftLeft 1 k)) O)))
        (Nat.mul (Nat.pred (Nat.shiftLeft 1 k)) O)) 16))) []
/-- the key of the star of `v`: two bits for the degree, the least rotation of the letters, last bit turned; `f1`, `f0`: bits of the degree of `v` as 0/1 -/
def keyW (O : Nat) (N : Nat → Nat) (l1 l0 Nv f1 f0 : Nat) : Nat :=
  (fun w => Nat.xor O (Nat.lor (Nat.lor (Nat.shiftLeft f1 15) (Nat.shiftLeft f0 14)) (canL O (nt O (Nat.mul 4294967295 f0)) (nt O (Nat.mul 4294967295 f1)) 6 w w))) (walk6 O N l1 l0 Nv)
end T25.Lane
