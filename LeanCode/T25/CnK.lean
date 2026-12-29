module

public import T25.RefCertC

/-! The comparison with a table under linear inequalities of nearer copies, kernel part (`Init` only): the polynomials of `T25/RefCertK.lean` with one
additional term `(∑ᵢ lᵢ · uᵢ) (∑ⱼ |uⱼ|²)`. The 75 numbers `l` are the sum of the multipliers of the copies times their displacements. -/

@[expose] public section
namespace T25.Ref.Cert
open CAP
section
variable {α : Type} (A : Ar α)
/-- `2 ^ 171 * (l · u)` for the vector `l` with the factor `2 ^ 32`. -/
def liP (l : V3 Int) (u : V3 α) : α := A.mul (A.int (pw 139)) (dot3 A (cst3 A l) u)
/-- The part of the additional term for two points. -/
def exP (l m : V3 Int) (u v : V3 α) : α := A.add (A.mul (liP A l u) (sq3 A v)) (A.mul (liP A m v) (sq3 A u))
end
variable (D : Dat) (E : Nat)
/-- The vector `i` of the linear form. -/
noncomputable def lP (i : Nat) : V3 Int := pt37 E (Nat.mul 3 i)
/-- The part of the pair polynomial that depends on both points has only small coefficients. -/
noncomputable def mixN (i j : Nat) : Bool :=
  small 216 145 1077 (Int.add (hP intAr D.W (ptD D i) (ptD D j) (prD D i j) (at3 216 17 36 44) (at3 216 75 193 269))
    (exP intAr (lP E i) (lP E j) (at3 216 17 36 44) (at3 216 75 193 269)))
/-- The one-point polynomial has only small coefficients. -/
noncomputable def oneN (i : Nat) : Bool :=
  small 216 145 101 (Int.add (onP intAr D.W D.R2 D.la (ptD D) (prD D) (diD D) i (at3 216 1 5 25))
    (Int.mul (liP intAr (lP E i) (at3 216 1 5 25)) (sq3 intAr (at3 216 1 5 25))))
end T25.Ref.Cert
