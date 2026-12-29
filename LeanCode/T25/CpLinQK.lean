module

public import T25.CpLinPK

/-! The additional polynomial of a comparison on a shell with PRODUCTS of the inequalities of two copies (`Init` only). From `p · z ≤ h` and `p' · z ≤ h'` follows
`0 ≤ (h - p · z) (h' - p' · z)`, hence `k (((p - p') · z) ^ 2 - ((p + p') · z) ^ 2) ≤ 4 k h h' - 4 k (h p' + h' p) · z`. The linear terms of all products are added first,
`ℓ = Σ k (h p' + h' p) = a v + rest`, and only their sum is paid: `- 4 a (v · z) - n (v · z) ^ 2 ≤ 4 a ^ 2 / n`. -/

@[expose] public section
namespace T25.Start
open CAP T25.Ref.Cert

/-- A product: two vectors with the bounds of their products with `z`, the combinations of copies with the bounds of the rests, the weight. -/
structure Pq where
  p : Nat
  p' : Nat
  h : Nat
  h' : Nat
  L : List Cp
  g : Nat
  L' : List Cp
  g' : Nat
  k : Nat
/-- The sum of the linear terms: the vector, its factor, the weight of its square, the bound of the rest, the bound of everything. -/
structure Qx where
  v : Nat
  a : Nat
  n : Nat
  w : Nat
  H : Nat

noncomputable def pqD (p : Pq) (r : Nat) : Int := Int.sub (lz p.p r) (lz p.p' r)
noncomputable def pqS (p : Pq) (r : Nat) : Int := Int.add (lz p.p r) (lz p.p' r)
noncomputable def pqE (L : List Pq) : Int := List.rec (motive := fun _ => Int) 0
  (fun p _ ih => Int.add (Int.sub (Int.mul (Int.ofNat p.k) (Int.mul (colV (pqD p)) (rowV (pqD p)))) (Int.mul (Int.ofNat p.k) (Int.mul (colV (pqS p)) (rowV (pqS p))))) ih) L
/-- The sum of the linear terms. -/
noncomputable def pqL (L : List Pq) (r : Nat) : Int := List.rec (motive := fun _ => Int) 0
  (fun p _ ih => Int.add (Int.mul (Int.ofNat p.k) (Int.add (Int.mul (Int.ofNat p.h) (lz p.p' r)) (Int.mul (Int.ofNat p.h') (lz p.p r)))) ih) L
noncomputable def pqH (L : List Pq) : Nat := List.rec (motive := fun _ => Nat) 0 (fun p _ ih => Nat.add (Nat.mul p.k (Nat.mul p.h p.h')) ih) L
noncomputable def pqT (c q R : Nat) (p : Pq) : Bool :=
  and (and (wiS c q R 1 p.p p.h p.g p.L) (wiS c q R 1 p.p' p.h' p.g' p.L'))
    (and (al (fun r => and (Nat.ble (Int.natAbs (pqD p r)) 32768) (Nat.ble (Int.natAbs (pqS p r)) 32768)) 75) (Nat.ble p.k 4096))
noncomputable def pqOk (c q R : Nat) (L : List Pq) : Bool := List.rec (motive := fun _ => Bool) true (fun p _ ih => and (pqT c q R p) ih) L
noncomputable def qxT (R : Nat) (L : List Pq) (x : Qx) : Bool :=
  and (and (al (fun r => Nat.ble (Int.natAbs (lz x.v r)) 32768) 75) (and (Nat.ble 1 x.n) (Nat.ble x.n 4096)))
    (and (Nat.ble (ssq (fun r => Int.sub (pqL L r) (Int.mul (Int.ofNat x.a) (lz x.v r))) 75) (Nat.mul x.w x.w))
      (Nat.ble (Nat.add (Nat.mul (Nat.mul 4194304 x.n) (pqH L)) (Nat.add (Nat.mul 4194304 (Nat.mul x.a x.a)) (Nat.mul (Nat.mul 4 x.n) (Nat.mul x.w R)))) (Nat.mul (Nat.mul x.H x.n) 1048576)))

/-- The number of the additional polynomial is that of the combination (`linXP` with the products). -/
noncomputable def linXQ (X : Xt) (c q : Nat) (l : Lin) (P : List Pa) (Q : List Pq) (x : Qx) : Bool :=
  and (and (and (itOk c q l.I) (and (wiOk c q l.R l.W) (and (paOk c q l.R P) (and (pqOk c q l.R Q) (qxT l.R Q x)))))
      (and (formOk l.M) (and (Nat.ble l.T 16777216) (and (Nat.ble l.a l.b) (and (Nat.ble l.b 1048576) (Nat.ble (Nat.mul l.b 1048576) (Nat.mul l.R l.R)))))))
    (and (Nat.blt (Nat.add (Nat.mul 256 (itC l.I)) (Nat.mul 70368744177664 (Nat.add (Nat.add (Nat.mul 10 (List.length Q)) 5) (Nat.add (Nat.mul 10 (List.length P)) (Nat.add (Nat.mul 5 (List.length l.W)) (Nat.add (Nat.mul 6 (List.length l.M)) 40)))))) 576460752303423488)
      (and (decide (Int.ofNat X.e = Int.add (Int.sub (Int.add (Int.add (Int.add (Int.add (Int.mul 256 (itE c l.I)) (wiE l.W)) (paE P))
          (Int.sub (pqE Q) (Int.mul (Int.ofNat x.n) (Int.mul (colV (lz x.v)) (rowV (lz x.v)))))) (Int.mul (Int.ofNat l.a) (diaF l.M)))
          (Int.mul (Int.ofNat (Nat.mul l.T (Nat.add l.a l.b))) oneE)) (Int.mul (pw 59) (Int.ofNat (ones 60 16875)))))
        (decide (Int.ofNat X.k = Int.add (Int.sub (Int.mul (Int.ofNat l.T) oneF) (rowF l.M)) (Int.mul (pw 47) (Int.ofNat (ones 60 225)))))))
end T25.Start
