module

public import T25.CpLinK

/-! The additional polynomial of a comparison on a shell with PAIRS of copies (`Init` only): from `p · z ≤ h` and `p' · z ≤ h` follows
`|(p - p') · z| ≤ 2 h - (p + p') · z`, hence `m₁ ((p - p') · z) ^ 2 - m₂ ((p + p') · z) ^ 2 ≤ H` whenever `4 h ^ 2 m₁ m₂ ≤ H (m₂ - m₁)`. -/

@[expose] public section
namespace T25.Start
open CAP T25.Ref.Cert

/-- A pair: two vectors with the factor `2 ^ 20`, the common bound of their products with `z`, the combinations of copies with the bounds of the rests, the weights. -/
structure Pa where
  p : Nat
  p' : Nat
  h : Nat
  L : List Cp
  g : Nat
  L' : List Cp
  g' : Nat
  m : Nat
  n : Nat
  H : Nat

/-- The difference and the sum of the two vectors. -/
noncomputable def paD (p : Pa) (r : Nat) : Int := Int.sub (lz p.p r) (lz p.p' r)
noncomputable def paS (p : Pa) (r : Nat) : Int := Int.add (lz p.p r) (lz p.p' r)
noncomputable def paE (L : List Pa) : Int := List.rec (motive := fun _ => Int) 0
  (fun p _ ih => Int.add (Int.sub (Int.mul (Int.ofNat p.m) (Int.mul (colV (paD p)) (rowV (paD p)))) (Int.mul (Int.ofNat p.n) (Int.mul (colV (paS p)) (rowV (paS p))))) ih) L
noncomputable def paH (L : List Pa) : Nat := List.rec (motive := fun _ => Nat) 0 (fun p _ ih => Nat.add p.H ih) L
noncomputable def paT (c q R : Nat) (p : Pa) : Bool :=
  and (and (wiS c q R 1 p.p p.h p.g p.L) (wiS c q R 1 p.p' p.h p.g' p.L'))
    (and (al (fun r => and (Nat.ble (Int.natAbs (paD p r)) 32768) (Nat.ble (Int.natAbs (paS p r)) 32768)) 75)
      (and (Nat.blt p.m p.n) (and (Nat.ble p.n 4096) (Nat.ble (Nat.mul (Nat.mul 4 (Nat.mul p.h p.h)) (Nat.mul p.m p.n)) (Nat.mul p.H (Nat.sub p.n p.m))))))
noncomputable def paOk (c q R : Nat) (L : List Pa) : Bool := List.rec (motive := fun _ => Bool) true (fun p _ ih => and (paT c q R p) ih) L

/-- The number of the additional polynomial is that of the combination (`linX` with the pairs). -/
noncomputable def linXP (X : Xt) (c q : Nat) (l : Lin) (P : List Pa) : Bool :=
  and (and (and (itOk c q l.I) (and (wiOk c q l.R l.W) (paOk c q l.R P)))
      (and (formOk l.M) (and (Nat.ble l.T 16777216) (and (Nat.ble l.a l.b) (and (Nat.ble l.b 1048576) (Nat.ble (Nat.mul l.b 1048576) (Nat.mul l.R l.R)))))))
    (and (Nat.blt (Nat.add (Nat.mul 256 (itC l.I)) (Nat.mul 70368744177664 (Nat.add (Nat.mul 10 (List.length P)) (Nat.add (Nat.mul 5 (List.length l.W)) (Nat.add (Nat.mul 6 (List.length l.M)) 40))))) 576460752303423488)
      (and (decide (Int.ofNat X.e = Int.add (Int.sub (Int.add (Int.add (Int.add (Int.mul 256 (itE c l.I)) (wiE l.W)) (paE P)) (Int.mul (Int.ofNat l.a) (diaF l.M)))
          (Int.mul (Int.ofNat (Nat.mul l.T (Nat.add l.a l.b))) oneE)) (Int.mul (pw 59) (Int.ofNat (ones 60 16875)))))
        (decide (Int.ofNat X.k = Int.add (Int.sub (Int.mul (Int.ofNat l.T) oneF) (rowF l.M)) (Int.mul (pw 47) (Int.ofNat (ones 60 225)))))))
end T25.Start
