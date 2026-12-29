module

public import T25.CpK

/-! The kernel part of the polynomials (`Init` only) with the square of one form: `T25/CpK.lean` with the additional term `- (∑ᵢ (row i of b) · m(uᵢ)) ^ 2`,
where `m(u)` are the nine functions `x, y, z, xx, xy, xz, yy, yz, zz`. -/

@[expose] public section
namespace T25.Ref.Cert
open CAP

/-- The additional polynomial (`Xt`) and the form: 225 numbers with the factor `2 ^ 20`, 32 bits in slots of 60 bits. -/
structure Xs extends Xt where
  b : Nat

section
variable {α : Type} (A : Ar α)
/-- The part for the ordered pair `(i, j)`, times `2 ^ 171`. -/
noncomputable def xpS (z k b i j : Nat) (u v : V3 α) : α :=
  mon9 A v fun fv => mon9 A u fun fu =>
  A.sub (A.add (A.mul (A.int (pw 131)) (A.add (A.add (A.mul u.x (dots A 60 60 z fv (Nat.mul 9 j)))
      (A.mul u.y (dots A 60 60 z fv (Nat.add 225 (Nat.mul 9 j))))) (A.mul u.z (dots A 60 60 z fv (Nat.add 450 (Nat.mul 9 j))))))
    (A.mul (A.int (pw 151)) (A.mul (sq3 A v) (dots A 60 48 k fu (Nat.mul 9 i)))))
    (A.mul (A.int (pw 131)) (A.mul (dots A 60 32 b fu (Nat.mul 9 i)) (dots A 60 32 b fv (Nat.mul 9 j))))
end

variable (D : Dat) (X : Xs)
/-- The part of the pair polynomial that depends on both points has only small coefficients. -/
noncomputable def mixS (i j : Nat) : Bool :=
  frcN (xRow X.toXt i) fun a => frcN (xRow X.toXt j) fun b =>
  small 216 145 1077 (Int.add (hP intAr D.W (ptD D i) (ptD D j) (prD D i j) (at3 216 17 36 44) (at3 216 75 193 269))
    (Int.add (xpS intAr a X.k X.b i j (at3 216 17 36 44) (at3 216 75 193 269)) (xpS intAr b X.k X.b j i (at3 216 75 193 269) (at3 216 17 36 44))))
/-- The one-point polynomial has only small coefficients. -/
noncomputable def oneS (i : Nat) : Bool :=
  frcN (xRow X.toXt i) fun a =>
  small 216 145 101 (Int.add (onP intAr D.W D.R2 D.la (ptD D) (prD D) (diD D) i (at3 216 1 5 25)) (xpS intAr a X.k X.b i i (at3 216 1 5 25) (at3 216 1 5 25)))
end T25.Ref.Cert
