module

public import T25.CnLinK
public import T25.CpK

/-! The additional polynomial of a comparison on a shell is a combination of the inequalities of the shell and of copies (`Init` only):
`∑ (p · z - k) Nₚ(z) + ∑ (v · z) ^ 2 + (a - |z|²) M(z) - T (s - |z|²) |z|²` with nonnegative quadratic forms `Nₚ` and `M` that are sums over the points. -/

@[expose] public section
namespace T25.Start
open CAP T25.Ref.Cert

/-- The number `t` of a quadratic form in three variables: the coefficients of `xx, xy, xz, yy, yz, zz` with the factor `2 ^ 20`. -/
noncomputable def fd (n t : Nat) : Int := dec 24 24 n t
def rA (t : Nat) : Nat := slot 2 2368 t
def cB (t : Nat) : Nat := slot 2 2660 t

/-- The form is positive. -/
noncomputable def psd3 (n : Nat) : Bool :=
  and (decide (0 < fd n 0)) (and (decide (0 < Int.sub (Int.mul 4 (Int.mul (fd n 0) (fd n 3))) (Int.mul (fd n 1) (fd n 1))))
    (decide (0 ≤ Int.sub (Int.sub (Int.sub (Int.add (Int.mul 4 (Int.mul (fd n 0) (Int.mul (fd n 3) (fd n 5)))) (Int.mul (fd n 1) (Int.mul (fd n 2) (fd n 4))))
      (Int.mul (fd n 0) (Int.mul (fd n 4) (fd n 4)))) (Int.mul (fd n 3) (Int.mul (fd n 2) (fd n 2)))) (Int.mul (fd n 5) (Int.mul (fd n 1) (fd n 1))))))
/-- A form of the points: a list of points and forms. -/
noncomputable def formOk (l : List (Nat × Nat)) : Bool := List.rec (motive := fun _ => Bool) true (fun p _ ih => and (and (Nat.blt p.1 25) (psd3 p.2)) ih) l

/-- The form as a row of 225 numbers, and as the diagonal blocks of the 75 rows. -/
noncomputable def rowF (l : List (Nat × Nat)) : Int := List.rec (motive := fun _ => Int) 0
  (fun p _ ih => Int.add (smZ (fun t => Int.mul (fd p.2 t) (pw (Nat.mul 60 (Nat.add (Nat.mul 9 p.1) (Nat.add 3 t))))) 6) ih) l
noncomputable def diaF (l : List (Nat × Nat)) : Int := List.rec (motive := fun _ => Int) 0
  (fun p _ ih => Int.add (smZ (fun t => Int.mul (fd p.2 t) (pw (Nat.mul 60 (Nat.add (Nat.mul 225 (Nat.add (Nat.mul 3 p.1) (rA t))) (Nat.add (Nat.mul 9 p.1) (cB t)))))) 6) ih) l
/-- A vector as a column of 75 numbers, and as a row of 225 numbers. -/
noncomputable def colV (f : Nat → Int) : Int := smZ (fun r => Int.mul (f r) (pw (Nat.mul 60 (Nat.mul 225 r)))) 75
noncomputable def rowV (f : Nat → Int) : Int := smZ (fun r => Int.mul (f r) (pw (Nat.mul 60 (Nat.add (Nat.mul 9 (Nat.div r 3)) (Nat.mod r 3))))) 75
noncomputable def oneE : Int := smZ (fun r => pw (Nat.mul 60 (Nat.add (Nat.mul 225 r) (Nat.add (Nat.mul 9 (Nat.div r 3)) (Nat.mod r 3))))) 75
noncomputable def oneF : Int := smZ (fun r => pw (Nat.mul 60 (Nat.add (Nat.mul 9 (Nat.div r 3)) (Nat.add 3 (slot 3 344 (Nat.mod r 3)))))) 75

/-- A copy with its form (here with the factor `2 ^ 12`): the rounded points with the factor `2 ^ 20`, the number of its power, the bound of `2 (C - c) · z`
with the factor `2 ^ 20`, a bound `d` of the coordinates of `C - c` and a bound `w` of the numbers of the forms. -/
structure It where
  C : Nat
  Q : Nat
  k : Nat
  d : Nat
  w : Nat
  n : List (Nat × Nat)
/-- All numbers of the forms are at most `w`. -/
noncomputable def formLe (w : Nat) (l : List (Nat × Nat)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun p _ ih => and (al (fun t => Nat.ble (Int.natAbs (fd p.2 t)) w) 6) ih) l
/-- A direction with the factor `2 ^ 20`, the bound of its product with `z`, the combinations of copies for both signs, and the bounds of the rests. -/
structure Wi where
  v : Nat
  h : Nat
  L : List Cp
  g : Nat
  L' : List Cp
  g' : Nat

/-- The data of a combination: `a / 2 ^ 20 ≤ |z|² ≤ b / 2 ^ 20 ≤ (R / 2 ^ 20) ^ 2`. -/
structure Lin where
  I : List It
  W : List Wi
  M : List (Nat × Nat)
  T : Nat
  a : Nat
  b : Nat
  R : Nat

noncomputable def itE (c : Nat) (L : List It) : Int := List.rec (motive := fun _ => Int) 0
  (fun p _ ih => Int.add (Int.sub (Int.mul (colV fun r => Int.mul 2 (Int.sub (lz p.C r) (lz c r))) (rowF p.n)) (Int.mul (Int.ofNat p.k) (diaF p.n))) ih) L
noncomputable def itC (L : List It) : Nat := List.rec (motive := fun _ => Nat) 0 (fun p _ ih => Nat.add (Nat.mul (Nat.add (Nat.mul 2 p.d) p.k) (Nat.mul (List.length p.n) (Nat.mul 6 p.w))) ih) L
noncomputable def itOk (c q : Nat) (L : List It) : Bool := List.rec (motive := fun _ => Bool) true
  (fun p _ ih => and (and (formOk p.n) (and (and (formLe p.w p.n) (al (fun r => Nat.ble (Int.natAbs (Int.sub (lz p.C r) (lz c r))) p.d) 75))
    (Nat.ble (frcN (cpW c p.C) fun W => Nat.add (Nat.add W q) (Nat.add 16777217 (Nat.div W 65536))) (Nat.add (Nat.mul p.k 1048576) p.Q)))) ih) L
noncomputable def wiE (L : List Wi) : Int := List.rec (motive := fun _ => Int) 0 (fun p _ ih => Int.add (Int.mul (colV (lz p.v)) (rowV (lz p.v))) ih) L
noncomputable def wiH (L : List Wi) : Nat := List.rec (motive := fun _ => Nat) 0 (fun p _ ih => Nat.add (Nat.mul p.h p.h) ih) L
/-- The bound of a direction, for the sign `s`. -/
noncomputable def wiS (c q R : Nat) (s : Int) (v h g : Nat) (L : List Cp) : Bool :=
  and (Nat.ble (ssq (fun r => Int.sub (Int.mul s (Int.mul 4096 (lz v r))) (linR c L r)) 75) (Nat.mul g g))
    (Nat.ble (Nat.add (cpA c q L) (Nat.mul g R)) (Nat.add (Nat.mul h 4294967296) (cpB L)))
noncomputable def wiOk (c q R : Nat) (L : List Wi) : Bool := List.rec (motive := fun _ => Bool) true
  (fun p _ ih => and (and (wiS c q R 1 p.v p.h p.g p.L) (wiS c q R (-1) p.v p.h p.g' p.L')) ih) L

/-- The number of the additional polynomial is that of the combination. -/
noncomputable def linX (X : Xt) (c q : Nat) (l : Lin) : Bool :=
  and (and (and (itOk c q l.I) (wiOk c q l.R l.W)) (and (formOk l.M) (and (Nat.ble l.T 16777216) (and (Nat.ble l.a l.b) (and (Nat.ble l.b 1048576) (Nat.ble (Nat.mul l.b 1048576) (Nat.mul l.R l.R)))))))
    (and (Nat.blt (Nat.add (Nat.mul 256 (itC l.I)) (Nat.mul 70368744177664 (Nat.add (Nat.mul 5 (List.length l.W)) (Nat.add (Nat.mul 6 (List.length l.M)) 40)))) 576460752303423488)
      (and (decide (Int.ofNat X.e = Int.add (Int.sub (Int.add (Int.add (Int.mul 256 (itE c l.I)) (wiE l.W)) (Int.mul (Int.ofNat l.a) (diaF l.M)))
          (Int.mul (Int.ofNat (Nat.mul l.T (Nat.add l.a l.b))) oneE)) (Int.mul (pw 59) (Int.ofNat (ones 60 16875)))))
        (decide (Int.ofNat X.k = Int.add (Int.sub (Int.mul (Int.ofNat l.T) oneF) (rowF l.M)) (Int.mul (pw 47) (Int.ofNat (ones 60 225)))))))
end T25.Start
