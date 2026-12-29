module

public import T25.CellRegSK

/-! # The trace test of a region in the kernel (`Init` only)

The sum of the squares of the quadratic forms `F_s` of a region is at most `32 |d|² (d, M d) / 2 ^ 29` if a matrix `N ≥ M⁻¹` is given for which the
matrix of the traces `tr (F_s N F_t)` is at most `32`. Forms with the coefficient zero are left out; the trace is zero if the pairs `s`, `t` have no
point in common. No matrix except the triangle of `N` is stored: the block matrix of `M` and `N` (order 150) and the matrix of the traces are
assembled here and handed to `Pd.pd`. Meaning: `T25/TrS.lean`. -/

@[expose] public section
namespace T25.Ref.Cell.Tr
open CAP T25.Pd

/-- The entry `(r, c)` of the symmetric matrix `W`: 43 bits, offset `2 ^ 42`, unit `2 ^ (-36)`; `c ≤ r` has the lane `r (r + 1) / 2 + c`. -/
noncomputable def wv (W r c : Nat) : Nat :=
  slot 43 W (cond (Nat.ble c r) (Nat.add (Nat.div (Nat.mul r (Nat.add r 1)) 2) c) (Nat.add (Nat.div (Nat.mul c (Nat.add c 1)) 2) r))

/-- The parameters of the definite matrices of this file. -/
def par (n : Nat) : Par := ⟨n, 82, 66, 34, 78, 35, 100, 1073741824, 12⟩

/-! ### The block matrix -/

noncomputable def topR (M i : Nat) : Nat :=
  Nat.add (frcN (Nat.land (Nat.shiftRight M (Nat.mul 36 (Nat.sub (Nat.mul 75 i) (Nat.div (Nat.mul i (Nat.sub i 1)) 2)))) (mask (Nat.mul 36 (Nat.sub 75 i)))) fun R =>
      Nat.shiftLeft (sm (fun s => Nat.shiftLeft (slot 36 R s) (Nat.mul 82 s)) (Nat.sub 75 i)) (Nat.add (Nat.mul 82 i) 31))
    (Nat.shiftLeft (Nat.sub (Nat.shiftLeft (ones 82 75) 66) (Nat.shiftLeft 1 (Nat.add (Nat.mul 82 i) 60))) 6150)
noncomputable def botR (W i : Nat) : Nat :=
  Nat.shiftLeft (sm (fun s => Nat.shiftLeft (wv W (Nat.add i s) i) (Nat.mul 82 s)) (Nat.sub 75 i)) (Nat.add (Nat.mul 82 (Nat.add 75 i)) 24)
/-- `M` and `N` with the coupling `-1`, in the unit `2 ^ (-60)`. -/
noncomputable def blk (M W : Nat) : Nat :=
  Nat.add (sm (fun i => Nat.shiftLeft (topR M i) (Nat.mul 12300 i)) 75)
    (Nat.shiftLeft (sm (fun i => Nat.shiftLeft (botR W i) (Nat.mul 12300 i)) 75) 922500)

/-! ### Points and forms -/

/-- The row `r` of `N` in lanes of 352 bits: the column `3 k + b` has the lane `9 k + 3 b`. -/
noncomputable def xr (W r : Nat) : Nat :=
  sm (fun k => Nat.shiftLeft (sm (fun b => Nat.shiftLeft (wv W r (Nat.add (Nat.mul 3 k) b)) (Nat.mul 1056 b)) 3) (Nat.mul 3168 k)) 25

/-- A point of the root: the number, the coordinates, the three rows of `N`, and `a + 2 ^ 352 b + 2 ^ 704 c`. -/
structure Pn where
  i : Nat
  x : Nat
  y : Nat
  z : Nat
  a : Nat
  b : Nat
  c : Nat
  t : Nat

noncomputable def pn (g W i : Nat) (F : Pn → Bool) : Bool :=
  frcN (slot 22 g (Nat.mul 3 i)) fun x => frcN (slot 22 g (Nat.add (Nat.mul 3 i) 1)) fun y => frcN (slot 22 g (Nat.add (Nat.mul 3 i) 2)) fun z =>
  frcN (xr W (Nat.mul 3 i)) fun a => frcN (xr W (Nat.add (Nat.mul 3 i) 1)) fun b => frcN (xr W (Nat.add (Nat.mul 3 i) 2)) fun c =>
  frcN (Nat.add a (Nat.add (Nat.shiftLeft b 352) (Nat.shiftLeft c 704))) fun t => F ⟨i, x, y, z, a, b, c, t⟩
noncomputable def pns (g W n : Nat) : (List Pn → Bool) → Bool :=
  Nat.rec (motive := fun _ => (List Pn → Bool) → Bool) (fun F => F []) (fun k ih F => pn g W k fun p => ih fun l => F (p :: l)) n

/-- A form: the points `i < j` of a pair, or `i` and `j = 25` for a point; `k` is `j`, or 26 for a point; the strip `S` of `F N` (blocks of nine lanes
for the points, offset `2 ^ 181`; the block 26 is the offset), the entries of `F` in reverse order, positive and negative part. -/
structure Fe where
  i : Nat
  j : Nat
  k : Nat
  S : Nat
  P : Nat
  N : Nat

/-- The offset of the strips, with the block 26. -/
def offS : Nat := Nat.add (Nat.shiftLeft (ones 352 225) 181) (Nat.shiftLeft (Nat.shiftLeft (ones 352 9) 181) 82368)
/-- `1 + 2 ^ 1408 + 2 ^ 2816`: the unit matrix. -/
def idm : Nat := Nat.add 1 (Nat.add (Nat.shiftLeft 1 1408) (Nat.shiftLeft 1 2816))
noncomputable def v3 (w x y z : Nat) : Nat := Nat.add x (Nat.add (Nat.shiftLeft y w) (Nat.shiftLeft z (Nat.mul 2 w)))
noncomputable def ls (x y z : Nat) (p : Pn) : Nat := Nat.add (Nat.mul x p.a) (Nat.add (Nat.mul y p.b) (Nat.mul z p.c))

/-- The form of the pair `p, q`, with `la = l a`, `lb = l b`. -/
noncomputable def pairF (of id la lb : Nat) (p q : Pn) (F : Fe → Bool) : Bool :=
  frcN (Nat.sub p.x q.x) fun x => frcN (Nat.sub p.y q.y) fun y => frcN (Nat.sub p.z q.z) fun z =>
  frcN (Nat.sub q.x p.x) fun x' => frcN (Nat.sub q.y p.y) fun y' => frcN (Nat.sub q.z p.z) fun z' =>
  frcN (Nat.mul lb (Nat.add (Nat.add (Nat.mul x x) (Nat.mul x' x')) (Nat.add (Nat.add (Nat.mul y y) (Nat.mul y' y')) (Nat.add (Nat.mul z z) (Nat.mul z' z'))))) fun d =>
  frcN (Nat.mul la (v3 352 x y z)) fun u => frcN (Nat.mul la (v3 352 x' y' z')) fun u' =>
  frcN (Nat.add (ls x y z p) (ls x' y' z' q)) fun e => frcN (Nat.add (ls x' y' z' p) (ls x y z q)) fun e' =>
  frcN (Nat.sub (Nat.add of (Nat.add (Nat.add (Nat.mul u e) (Nat.mul u' e')) (Nat.mul d q.t)))
    (Nat.add (Nat.add (Nat.mul u e') (Nat.mul u' e)) (Nat.mul d p.t))) fun S =>
  frcN (Nat.mul la (v3 352 z y x)) fun r => frcN (Nat.mul la (v3 352 z' y' x')) fun r' =>
  frcN (v3 1056 z y x) fun R => frcN (v3 1056 z' y' x') fun R' =>
  frcN (Nat.add (Nat.mul r R) (Nat.mul r' R')) fun P => frcN (Nat.add (Nat.add (Nat.mul r R') (Nat.mul r' R)) (Nat.mul d id)) fun N =>
  F ⟨p.i, q.i, q.i, S, P, N⟩
/-- The form of the point `p`; `v` is the coefficient, `u` the strip of the offset of `N`. -/
noncomputable def ptF (of id u v : Nat) (p : Pn) (F : Fe → Bool) : Bool :=
  frcN (Nat.sub (Nat.add of (Nat.mul v p.t)) (Nat.mul v u)) fun S => frcN (Nat.mul v id) fun P => F ⟨p.i, 25, 26, S, P, 0⟩

/-- The pairs of the point `q` with the points of the list. -/
noncomputable def prsF (of id l a b : Nat) (q : Pn) (L : List Pn) : (List Fe → Bool) → List Fe → Bool :=
  List.rec (motive := fun _ => (List Fe → Bool) → List Fe → Bool) (fun F acc => F acc)
    (fun p _ ih F acc => frcN (ix p.i q.i) fun e => frcN (slot 48 l e) fun l =>
      cond (Nat.beq l 0) (ih F acc) (frcN (Nat.mul l (slot 40 a e)) fun la => frcN (Nat.mul l (slot 40 b e)) fun lb =>
        pairF of id la lb p q fun f => ih F (f :: acc))) L
noncomputable def allF (of id u l a b nu : Nat) (L : List Pn) : (List Fe → Bool) → List Fe → Bool :=
  List.rec (motive := fun _ => (List Fe → Bool) → List Fe → Bool) (fun F acc => F acc)
    (fun q L ih F acc => ptF of id u (Nat.shiftLeft (slot 40 nu q.i) 80) q fun f => prsF of id l a b q L (ih F) (f :: acc)) L

/-! ### The matrix of the traces -/

noncomputable def eqn (a b : Nat) : Nat := cond (Nat.beq a b) 1 0
/-- The entry of the forms `s`, `t`: the offset `bias` (unit `2 ^ (-60)`) minus the trace, rounded down. If something does not fit, the value is `2 ^ 81`,
and `pd` fails. -/
noncomputable def en (bias : Nat) (s t : Fe) : Nat :=
  frcN (Nat.add (eqn s.i t.i) (eqn s.j t.k)) fun A => frcN (Nat.add (eqn s.i t.k) (eqn s.j t.i)) fun B =>
  cond (Nat.beq (Nat.add A B) 0) bias (
    frcN (slot 3168 s.S t.i) fun x => frcN (slot 3168 s.S t.k) fun y =>
    frcN (Nat.add (slot 352 (Nat.mul x t.P) 8) (slot 352 (Nat.mul y t.N) 8)) fun p =>
    frcN (Nat.add (slot 352 (Nat.mul x t.N) 8) (slot 352 (Nat.mul y t.P) 8)) fun n =>
    frcN (Nat.add (Nat.mul A p) (Nat.mul B n)) fun p' => frcN (Nat.add (Nat.shiftLeft bias 200) (Nat.add (Nat.mul A n) (Nat.mul B p))) fun b =>
    frcN (Nat.shiftRight (Nat.sub b p') 200) fun e =>
    cond (Nat.ble p' b) (cond (Nat.blt e 147573952589676412928) e 2417851639229258349412352) 2417851639229258349412352)
noncomputable def row (s : Fe) (l : List Fe) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun t _ ih => Nat.add (en 73786976294838206464 s t) (Nat.shiftLeft ih 82)) l
/-- `32 - tr`, less `m` units on the diagonal, as a packed matrix of order `m`. -/
noncomputable def mat (m : Nat) (l : List Fe) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun s l ih =>
    Nat.add (Nat.add (en (Nat.sub 110680464442257309696 m) s s) (Nat.shiftLeft (row s l) 82)) (Nat.shiftLeft ih (Nat.mul 82 (Nat.add m 1)))) l
noncomputable def len (l : List Fe) : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.add ih 1) l

/-- **The test of the squares of a region**; `W` is the triangle of `N`, `m` the number of the forms. -/
noncomputable def sqK (R : Rg) (l a b nu W m : Nat) : Bool :=
  and (pd (par 150) (blk R.M W))
    (frcN offS fun of => frcN idm fun id => frcN (Nat.shiftLeft (ones 352 225) 42) fun u =>
      pns R.g W 25 fun L => allF of id u l a b nu L (fun fs => and (Nat.beq (len fs) m) (pd (par m) (mat m fs))) [])
end T25.Ref.Cell.Tr
