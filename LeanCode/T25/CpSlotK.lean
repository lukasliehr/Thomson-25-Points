module

public import T25.RefSlotK

/-! The scalar inequalities with a constant (`Init` only): `T25/RefSlotK.lean` with `c / 2 ^ 34` added to the difference of the two sides. -/

@[expose] public section
namespace T25.Ref.Cert
open CAP
section
variable {α : Type} (A : Ar α)
/-- The difference for `L = 0` with the constant, times the same positive number as in `dif0`. -/
def difC (g b c : Nat) (B : Bx α) : α :=
  A.add (dif0 A g b B) (A.bind (A.mul B.Nr B.Ns) fun a => A.bind (A.mul B.H B.H) fun h =>
    A.mul (A.mul (num A 1600) (A.mul (A.mul a a) a)) (A.mul (A.mul h h) (num A c)))
def bxC0 (V g b c S w0 w1 : Nat) (P0 P1 : Int) (x y v : α) : α := boxB A V S w0 w1 P0 P1 x y v fun B _ => difC A g b c B
def bxC1 (V g b c S w0 w1 : Nat) (P0 P1 : Int) (x y v : α) : α :=
  boxB A V S w0 w1 P0 P1 x y v fun B l => A.add (difC A g b c B) (A.mul l (dif1 A g b B))
end

/-- Every box of the subdivision is accepted. -/
noncomputable def coverC (wd V g b c S : Nat) (t : Tr) : Nat → Nat → Int → Int → Bool :=
  Tr.rec (motive := fun _ => Nat → Nat → Int → Int → Bool)
    (fun w0 w1 P0 P1 =>
      Nat.ble w1 64 && (decide (Int.natAbs P0 ≤ 1048576) && decide (Int.natAbs P1 ≤ 1048576)) && (Nat.ble w0 64) &&
      nonneg wd 660 (bxC0 intAr V g b c S w0 w1 P0 P1 (pw wd) (pw (Nat.mul wd 12)) (pw (Nat.mul wd 60))) &&
      nonneg wd 660 (bxC1 intAr V g b c S w0 w1 P0 P1 (pw wd) (pw (Nat.mul wd 12)) (pw (Nat.mul wd 60))))
    (fun m _ _ ia ib w0 w1 P0 P1 => ia w0 w1 P0 m && ib w0 w1 m P1)
    (fun m _ _ ia ib w0 w1 P0 P1 => ia w0 m P0 P1 && ib m w1 P0 P1) t

/-- The scalar inequality for the class `k`: the tables `T` of the coefficients, `C` of the chords, `K` of the constants (slots of 34 bits, unit `2 ^ (-34)`). -/
noncomputable def slotClC (C T K V g k lo hi : Nat) (t : Tr) (l h : Int) : Bool :=
  frcN (slot 484 T k) fun b => frcN (slot 24 C k) fun S => frcN (slot 34 K k) fun c =>
    Nat.ble 1 S && Nat.ble S 2097152 && rangeOk V S lo hi l h && coverC 417 V g b c S t 0 64 l h
end T25.Ref.Cert
