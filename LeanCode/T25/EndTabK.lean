module

public import T25.RefData
public import T25.RefTabK

/-! Kernel checks (`Init` only) for the end ball: the integer table of a certificate is the critical configuration, rounded; the windows of the
chords contain all chords of a configuration near it. -/

@[expose] public section
namespace T25.Ref.Cert.EndT
open CAP CAP.Interval T25.Ref

/-- `|2 ^ 34 u + 2 ^ 36 - n| < 1` for the number `u` in the ball. -/
noncomputable def nearQ (u : Ball) (n : Nat) : Bool :=
  and (gtQ pr bi (ops.add u (ops.nat 4)) (Nat.sub n 1) 17179869184)
    (and (ltQ pr bi (ops.add u (ops.nat 4)) (Nat.add n 1) 17179869184) (Nat.ble 1 n))
/-- The coordinate `m` of the point `i`. -/
noncomputable def coorOk (D : Dat) (i m : Nat) : Bool :=
  frcB (ops.mul (bz ops envNear 0 0 i m).v (brad ops envNear 0 0 i).v) fun x => frcN (slot 37 D.x (Nat.add (Nat.mul 3 i) m)) fun n => nearQ x n
/-- All coordinates. -/
noncomputable def coorAll (D : Dat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i ih => and (and (coorOk D i 0) (and (coorOk D i 1) (coorOk D i 2))) ih) 25
/-- The window of the class `k` contains all chords at a distance at most `w / 10 ^ 4` from the chords of the class. -/
noncomputable def winB (D : Dat) (lo hi : Nat → Nat) (w k : Nat) : Bool :=
  frcN (sN D k) fun S => and (Nat.ble (Nat.mul (Nat.add (lo k) w) 1048576) (Nat.mul S 10000))
    (or (Nat.ble 20000 (hi k)) (Nat.ble (Nat.add (Nat.mul (Nat.add S 2) 10000) (Nat.mul w 1048576)) (Nat.mul (hi k) 1048576)))
end T25.Ref.Cert.EndT
