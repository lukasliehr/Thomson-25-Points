module
public import T25.GenWKernel
public import T25.LaneDef
/-! Kernel check of the price table of the lanes against the tables of the class. Definitions only (no Mathlib). -/
@[expose] public noncomputable section
namespace T25.Lane
open T25.Gen (Tr force)
set_option linter.unusedVariables false
/-- the letters of a word from the last one on: number `Q` of the word, `R` of the reversed word (digits 1 .. 4, base 5), number `c` of letters 7 -/
def dgs (K : Nat → Nat → Nat → Bool) (n : Nat) : Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Bool) (fun y Q P R c => K Q R c)
    (fun _ ih y Q P R c => force (Nat.land y 3) fun d => force (Nat.shiftRight y 2) fun y => force (Nat.add Q (Nat.mul (Nat.add d 1) P)) fun Q => force (Nat.mul 5 P) fun P =>
      force (Nat.add (Nat.mul 5 R) (Nat.add d 1)) fun R => force (Nat.add c (Nat.land d (Nat.shiftRight d 1))) fun c => ih y Q P R c) n
/-- entry with four fields, `i` = 8 times the number of the word -/
def entL (T : Tr) (l i : Nat) (f : Nat → Bool) : Bool :=
  force (Nat.add (Nat.add (Nat.land (Nat.shiftRight l 3) 3) 12) (Nat.mul 16 (Nat.div i 25000))) fun k =>
    force (Nat.land (Nat.shiftRight (T.get k) (Nat.mul 16 (Nat.mod i 25000))) GenW.M4) f
def mn (a b : Nat) : Nat := Bool.rec (motive := fun _ => Nat) b a (Nat.ble a b)
/-- half of the smaller field `j` -/
def hf (j e e' : Nat) : Nat := Nat.shiftRight (mn (Nat.land (Nat.shiftRight e (Nat.mul 32 j)) 65535) (Nat.land (Nat.shiftRight e' (Nat.mul 32 j)) 65535)) 1
/-- one entry `a = key + 2 ^ 16 * weight`, `b = price 0 + 2 ^ 16 * price 1` -/
def leaf (W : GenW.Cls) (a b : Nat) : Bool :=
  force (Nat.land a 65535) fun x => Bool.rec (motive := fun _ => Bool)
    (force (Nat.xor 1 x) fun z => force (Nat.shiftRight z 14) fun h => force (Nat.add 224 (Nat.mul 8 h)) fun l => force (Nat.shiftRight (Nat.land z 16383) (Nat.mul 2 (Nat.sub 3 h))) fun y =>
      dgs (fun Q R c => force (Nat.mul 8 Q) fun i => force (Nat.mul 8 R) fun i' => entL W.t2 l i fun e => entL W.t2 l i' fun e' =>
        and (Nat.beq b (Nat.add (hf 1 e e') (Nat.shiftLeft (hf 2 e e') 16)))
          (Bool.rec (motive := fun _ => Bool) (entL W.t1 l i fun e => entL W.t1 l i' fun e' => Nat.beq a (Nat.add x (Nat.shiftLeft (hf 0 e e') 16)))
            (Nat.beq a (Nat.add x (Nat.shiftLeft (hf 0 e e') 16))) (Nat.beq c 0))) (Nat.add 4 h) y 0 1 0 0)
    true (Nat.beq x 0)
/-- all lanes of two numbers with `2 ^ k` lanes -/
def spl (f : Nat → Nat → Bool) (k : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) f (fun k ih X Y => force (Nat.shiftLeft 32 k) fun m => force (Nat.sub (Nat.shiftLeft 1 m) 1) fun M =>
    and (force (Nat.land X M) fun X => force (Nat.land Y M) fun Y => ih X Y) (force (Nat.shiftRight X m) fun X => force (Nat.shiftRight Y m) fun Y => ih X Y)) k
/-- one row of the lane table -/
def entK (W : GenW.Cls) (k : Nat) (e : Nat × Nat) : Bool :=
  force e.1 fun X => force e.2 fun Y => force (Nat.shiftLeft 32 k) fun m => and (Nat.beq (Nat.shiftRight X m) 0) (and (Nat.beq (Nat.shiftRight Y m) 0) (spl (leaf W) k X Y))
end T25.Lane
