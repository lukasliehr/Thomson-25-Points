module

public import T25.CpLinQK
public import T25.CsK

/-! The additional polynomial of a comparison on a shell with products of two copies and with the square of ONE form with linear and quadratic terms (`Init` only):
`L(z) = β · z + ∑ᵢ Mᵢ(zᵢ)`. From `0 ≤ (L + g) ^ 2` follows `- L ^ 2 ≤ 2 g L + g ^ 2`; the quadratic terms `2 g Mᵢ` are replaced by `νᵢ |zᵢ| ^ 2 = - 2 νᵢ xᵢ · zᵢ`
(the points lie on the sphere), and the linear terms cancel those of the products. -/

@[expose] public section
namespace T25.Start
open CAP T25.Ref.Cert

/-- The square: the number `g` (factor `2 ^ 20`), the numbers `νᵢ` (factor `2 ^ 40`, slots of 60 bits), a bound of them, the bound of the rest of the linear terms, the bound of everything. -/
structure Sx where
  g : Nat
  nu : Nat
  N : Nat
  w : Nat
  H : Nat

noncomputable def sxB (b r : Nat) : Int := dec 60 32 b (Nat.add (Nat.mul 9 (Nat.div r 3)) (Nat.mod r 3))
noncomputable def sxM (b i t : Nat) : Int := dec 60 32 b (Nat.add (Nat.mul 9 i) (Nat.add 3 t))
noncomputable def sxN (nu i : Nat) : Int := dec 60 60 nu i
/-- The number `t` of the quadratic form of the point `i`. -/
noncomputable def sxQ (s : Sx) (b i t : Nat) : Int := Int.sub (cond (Nat.beq (rA t) (cB t)) (sxN s.nu i) 0) (Int.mul (Int.ofNat (Nat.mul 2 s.g)) (sxM b i t))
noncomputable def sxE (s : Sx) (b : Nat) : Int :=
  smZ (fun i => smZ (fun t => Int.mul (sxQ s b i t) (pw (Nat.mul 60 (Nat.add (Nat.mul 225 (Nat.add (Nat.mul 3 i) (rA t))) (Nat.add (Nat.mul 9 i) (cB t)))))) 6) 25
/-- The rest of the linear terms (factor `2 ^ 60`). -/
noncomputable def sxR (c b : Nat) (L : List Pq) (s : Sx) (r : Nat) : Int :=
  Int.sub (Int.mul 1048576 (Int.sub (Int.mul (Int.ofNat (Nat.mul 2 s.g)) (sxB b r)) (Int.mul 4 (pqL L r)))) (Int.mul (Int.mul 2 (sxN s.nu (Nat.div r 3))) (lz c r))
noncomputable def sxT (c R b : Nat) (L : List Pq) (s : Sx) : Bool :=
  and (and (al (fun i => and (Nat.ble (Int.natAbs (sxN s.nu i)) s.N) (al (fun t => Nat.ble (Int.natAbs (sxQ s b i t)) 281474976710656) 6)) 25)
      (Nat.ble (ssq (sxR c b L s) 75) (Nat.mul s.w s.w)))
    (Nat.ble (Nat.add (Nat.mul 1099511627776 (Nat.add (Nat.mul 4 (pqH L)) (Nat.mul s.g s.g))) (Nat.add (Nat.mul s.w R) (Nat.mul 32 (Nat.mul s.N R)))) (Nat.mul 1099511627776 s.H))

/-- The number of the additional polynomial is that of the combination (`linXQ` with the square of the form instead of the square of a vector). -/
noncomputable def linXS (X : Xs) (c q : Nat) (l : Lin) (P : List Pa) (Q : List Pq) (x : Sx) : Bool :=
  and (and (and (itOk c q l.I) (and (wiOk c q l.R l.W) (and (paOk c q l.R P) (and (pqOk c q l.R Q) (sxT c l.R X.b Q x)))))
      (and (formOk l.M) (and (Nat.ble l.T 16777216) (and (Nat.ble l.a l.b) (and (Nat.ble l.b 1048576) (Nat.ble (Nat.mul l.b 1048576) (Nat.mul l.R l.R)))))))
    (and (Nat.blt (Nat.add (Nat.mul 256 (itC l.I)) (Nat.mul 70368744177664 (Nat.add (Nat.add (Nat.mul 10 (List.length Q)) 600) (Nat.add (Nat.mul 10 (List.length P)) (Nat.add (Nat.mul 5 (List.length l.W)) (Nat.add (Nat.mul 6 (List.length l.M)) 40)))))) 576460752303423488)
      (and (decide (Int.ofNat X.e = Int.add (Int.sub (Int.add (Int.add (Int.add (Int.add (Int.mul 256 (itE c l.I)) (wiE l.W)) (paE P))
          (Int.add (pqE Q) (sxE x X.b))) (Int.mul (Int.ofNat l.a) (diaF l.M)))
          (Int.mul (Int.ofNat (Nat.mul l.T (Nat.add l.a l.b))) oneE)) (Int.mul (pw 59) (Int.ofNat (ones 60 16875)))))
        (decide (Int.ofNat X.k = Int.add (Int.sub (Int.mul (Int.ofNat l.T) oneF) (rowF l.M)) (Int.mul (pw 47) (Int.ofNat (ones 60 225)))))))
end T25.Start
