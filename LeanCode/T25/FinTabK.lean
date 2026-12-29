module
public import T25.LaneTabK
public import T25.HullCertTab
/-! Kernel check of the table of the test of finished hulls. Definitions only (no Mathlib).
`A` holds the value / 8 of every key in 16 bits. It is built from the records of the certificate (`lopA`); the lane tables are compared with it (`entF`). -/
@[expose] public noncomputable section
namespace T25.Lane
open T25.Gen (force)
open T25.HC1 (typ qa va)
set_option linter.unusedVariables false
def mx (a b : Nat) : Nat := Bool.rec (motive := fun _ => Nat) a b (Nat.ble a b)
/-- the key of three digits -/
def gk (a b c : Nat) (K : Nat → Bool) : Bool :=
  force (mn a b) fun a1 => force (mx a b) fun b1 => force (mn b1 c) fun b2 => force (mx b1 c) fun c2 => force (mn a1 b2) fun a3 => force (mx a1 b2) fun b3 =>
    force (Nat.add 1 (Nat.add a3 (Nat.add (Nat.mul 36 b3) (Nat.mul 1296 c2)))) K
/-- digit of a corner number `colour + 4 behind + 16 label` -/
def dq (q : Nat) : Nat := Nat.add (Nat.mul 4 (Nat.shiftRight q 4)) (Nat.land (Nat.shiftRight q 2) 3)
/-- the corner number is right for its label -/
def dqk (DT q : Nat) : Bool := and (Nat.ble (Nat.shiftRight q 4) 8) (Nat.beq (T25.HC9.qk DT (Nat.add (Nat.shiftRight q 4) (Nat.mul 16 (Nat.land (Nat.shiftRight q 2) 3)))) q)
/-- the least of the seven bounds -/
def mn7 (r : Nat) : Nat := mn (va r 120) (mn (va r 152) (mn (va r 184) (mn (va r 216) (mn (va r 248) (mn (va r 280) (va r 312))))))
/-- the record `j` enters -/
def stA (B DT h0 j acc : Nat) (K : Nat → Bool) : Bool :=
  force (typ B j) fun r => force (qa r 16) fun q0 => force (qa r 56) fun q1 => force (qa r 96) fun q2 =>
    and (dqk DT q0) (and (dqk DT q1) (and (dqk DT q2)
      (force (dq q0) fun d0 => force (dq q1) fun d1 => force (dq q2) fun d2 => gk d0 d1 d2 fun κ => force (mn7 r) fun v => force (Nat.shiftRight (Nat.sub v h0) 3) fun w =>
        and (Nat.ble h0 v) (and (Nat.ble w 65535) (and (Nat.beq (Nat.land (Nat.shiftRight acc (Nat.mul 16 κ)) 65535) 0) (force (Nat.lor acc (Nat.shiftLeft w (Nat.mul 16 κ))) K))))))
def lopA (B DT h0 : Nat) (n : Nat) : Nat → Nat → (Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → (Nat → Bool) → Bool) (fun _ acc K => K acc) (fun _ ih j acc K => stA B DT h0 j acc fun acc => force (Nat.add j 1) fun j => ih j acc K) n
/-- one entry of a lane table -/
def leafF (A a b : Nat) : Bool :=
  force (Nat.land a 65535) fun x => Bool.rec (motive := fun _ => Bool)
    (force (Nat.land (Nat.shiftRight A (Nat.mul 16 x)) 65535) fun w => and (Bool.rec (motive := fun _ => Bool) true false (Nat.beq w 0)) (and (Nat.beq b 0) (Nat.beq a (Nat.add x (Nat.mul 65536 w)))))
    true (Nat.beq x 0)
def entF (A k : Nat) (e : Nat × Nat) : Bool :=
  force e.1 fun X => force e.2 fun Y => force (Nat.shiftLeft 32 k) fun m => and (Nat.beq (Nat.shiftRight X m) 0) (and (Nat.beq (Nat.shiftRight Y m) 0) (spl (leafF A) k X Y))
end T25.Lane
