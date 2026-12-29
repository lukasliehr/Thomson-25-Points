module

public import T25.CellStepK
public import T25.CellTargetK

/-! The nearest table: the kernel tests (`Init` only). Meaning: `T25/BallNear.lean`.

A minimizer is given in the ball of the table for which its *power* (square of the distance minus square of the radius) is least, over all tables, relabellings
and isometries. So a copy `C` of a table gives a linear inequality, and a leaf is excluded when all its points have a smaller power for `C`. -/

@[expose] public section
namespace T25.Ref.Cell
open CAP

/-- A leaf of the table: ordinary (`r = 0` in the first step), or excluded by a nearer table (`V` is the test of the copy and of its number `q`). -/
noncomputable def leafN (E : Env) (T : Tbl) (R : Nat → Rg) (G V : Nat → Nat → Bool) (L : Lf) : Bool :=
  cond (Nat.beq L.s.r 0) (leaf E T R G L)
    (and (and (Nat.ble 1 L.s.l) (Nat.ble L.s.l L.s.t0)) (and (V L.s.c L.s.q) (fst E T L.lo L.hi L.s)))

/-- The last step of a leaf after region steps: a copy of another table is nearer. To be used as the test `G` of `leaf`. -/
noncomputable def endV (E : Env) (T : Tbl) (R : Nat → Rg) (V : Nat → Nat → Bool) (lo hi : Nat) (s : Stp) (c q : Nat) : Bool :=
  and (and (Nat.ble 1 s.l) (Nat.ble s.l s.tr)) (and (V s.c s.q) (nxt E T (R s.r) c q lo hi s))

/-- A leaf with region steps `L.l`, then the step `v` with a nearer table. -/
noncomputable def leafV (E : Env) (T : Tbl) (R : Nat → Rg) (V : Nat → Nat → Bool) (L : Lf) (v : Stp) : Bool :=
  leaf E T R (endV E T R V L.lo L.hi v) L

/-- The number `q'` of a copy with the error `e`: `rt`, `rs` are the radii of the two tables (unit `10 ^ (-5)`), `q` and `d` the rounded ball of the table. -/
noncomputable def nearK (rt rs q d e q' : Nat) : Bool :=
  and (and (Nat.ble d 1073741824) (Nat.ble e 1073741824))
    (Nat.ble (Nat.add (Nat.mul (Nat.mul rt rt) 1099511627776) (Nat.add (Nat.mul 13440000000000 (Nat.add d e)) (Nat.mul q' 10000000000)))
      (Nat.add (Nat.mul q 10000000000) (Nat.mul (Nat.mul rs rs) 1099511627776)))
end T25.Ref.Cell
