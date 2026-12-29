module

public import T25.CnK

/-! The comparison with a table on a shell, kernel part of the polynomials (`Init` only): the polynomials of `T25/RefCertK.lean` with the additional polynomial
`∑ᵢ ∑ⱼ (∑ₐ uᵢₐ · (row 3 i + a of e) · m(uⱼ) + |uⱼ|² (row i of k) · m(uᵢ))`, where `m(u)` are the nine functions `x, y, z, xx, xy, xz, yy, yz, zz`. -/

@[expose] public section
namespace T25.Ref.Cert
open CAP

/-- The additional polynomial: 75 rows of 225 numbers with the factor `2 ^ 40`, and 25 rows of 9 numbers with the factor `2 ^ 20`, in slots of 60 bits. -/
structure Xt where
  e : Nat
  k : Nat

section
variable {α : Type} (A : Ar α)
/-- The part for the ordered pair `(i, j)`, times `2 ^ 171`; `z` are the three rows of the point `i`. -/
noncomputable def xpP (z k i j : Nat) (u v : V3 α) : α :=
  mon9 A v fun fv => mon9 A u fun fu =>
  A.add (A.mul (A.int (pw 131)) (A.add (A.add (A.mul u.x (dots A 60 60 z fv (Nat.mul 9 j)))
      (A.mul u.y (dots A 60 60 z fv (Nat.add 225 (Nat.mul 9 j))))) (A.mul u.z (dots A 60 60 z fv (Nat.add 450 (Nat.mul 9 j))))))
    (A.mul (A.int (pw 151)) (A.mul (sq3 A v) (dots A 60 48 k fu (Nat.mul 9 i))))
end

variable (D : Dat) (X : Xt)
/-- The three rows of a point. -/
noncomputable def xRow (i : Nat) : Nat := slot 40500 X.e i
/-- The part of the pair polynomial that depends on both points has only small coefficients. -/
noncomputable def mixX (i j : Nat) : Bool :=
  frcN (xRow X i) fun a => frcN (xRow X j) fun b =>
  small 216 145 1077 (Int.add (hP intAr D.W (ptD D i) (ptD D j) (prD D i j) (at3 216 17 36 44) (at3 216 75 193 269))
    (Int.add (xpP intAr a X.k i j (at3 216 17 36 44) (at3 216 75 193 269)) (xpP intAr b X.k j i (at3 216 75 193 269) (at3 216 17 36 44))))
/-- The one-point polynomial has only small coefficients. -/
noncomputable def oneX (i : Nat) : Bool :=
  frcN (xRow X i) fun a =>
  small 216 145 101 (Int.add (onP intAr D.W D.R2 D.la (ptD D) (prD D) (diD D) i (at3 216 1 5 25)) (xpP intAr a X.k i i (at3 216 1 5 25) (at3 216 1 5 25)))
end T25.Ref.Cert
