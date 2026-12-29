module
public import T25.LaneLoop
/-! Lanes for the pruned search over triangulations, part 5: units as paths of cuts. Definitions only.
A unit repeats the first iterations of its root, keeps an interval of lanes, shifts it down, goes on with a new width, and so on; after the last cut it must end. -/
@[expose] public noncomputable section
namespace T25.Lane
set_option linter.unusedVariables false
/-- after `n` iterations the width must be `w`; the lanes `lo .. lo + len - 1` go on with the width `k` -/
structure Cu where
  n : Nat
  w : Nat
  lo : Nat
  len : Nat
  k : Nat
def cutX (lo len X : Nat) : Nat := Nat.land (Nat.shiftRight X (Nat.mul 32 lo)) (Nat.pred (Nat.shiftLeft 1 (Nat.mul 32 len)))
def FL.cut (lo len : Nat) (s : FL) : FL := (s.pl.map (cutX lo len)).fl
def GL.cut (lo len : Nat) (s : GL) : GL := ⟨cutX lo len s.q1, cutX lo len s.q2, cutX lo len s.q3, cutX lo len s.q4, cutX lo len s.q5, cutX lo len s.q6, cutX lo len s.q7, cutX lo len s.q8, cutX lo len s.q9,
  cutX lo len s.q10, cutX lo len s.q11, cutX lo len s.q12, cutX lo len s.q13, cutX lo len s.q14, cutX lo len s.q15, cutX lo len s.q16, cutX lo len s.q17, cutX lo len s.q18, cutX lo len s.q19, cutX lo len s.q20,
  cutX lo len s.q21, cutX lo len s.q22, cutX lo len s.q23, cutX lo len s.q24, cutX lo len s.q25, cutX lo len s.l1, cutX lo len s.l0, cutX lo len s.p, cutX lo len s.b0, cutX lo len s.b1, cutX lo len s.u⟩
def Lp.cut (lo len : Nat) (L : Lp) : Lp := Lp.rec .nil (fun z _ ih => .cons (z.cut lo len) ih) L
/-- the cut `c`, then `T` -/
def cutT (c : Cu) (T : Tl) : Tl := fun k P Z A F L oP oZ oA oF it nd fi er =>
  ite' (Nat.beq k c.w)
    ((fun P Z A F L => frc (cnt (ones c.k) P.u) fun oP => frc (cnt (ones c.k) Z.u) fun oZ => frc (cnt (ones c.k) A.u) fun oA => frc (cnt (ones c.k) F.u) fun oF => T c.k P Z A F L oP oZ oA oF it nd fi er)
      (P.cut c.lo c.len) (Z.cut c.lo c.len) (A.cut c.lo c.len) (F.cut c.lo c.len) (L.cut c.lo c.len))
    ⟨it, nd, fi, er, 0⟩
/-- the unit of a path; `f` = most iterations after the last cut -/
def pathT (I : Nat → Nat → Nat → FL → FL → FL → GL → Io) (E : Nat → GL → Nat) (C : Pol) (f : Nat) (p : List Cu) : Tl :=
  List.rec (motive := fun _ => Tl) (loop I E C stop f) (fun c _ ih => loop I E C (cutT c ih) c.n) p
/-- the path `p` from the start pool `S` of width `k` -/
def runP (I : Nat → Nat → Nat → FL → FL → FL → GL → Io) (E : Nat → GL → Nat) (C : Pol) (f k : Nat) (S : FL) (p : List Cu) : Rt :=
  pathT I E C f p k S FL.zero FL.zero GL.zero .nil (cnt (ones k) S.u) 0 0 0 0 0 0 0

/-! ## the tree of cuts -/
/-- the parts of one cut, in the order of the lanes: `leaf` = a unit, `node` = cut again after `n` more iterations (width then `w`, parts `t`) -/
inductive Kd where
  | nil
  | leaf (lo len k : Nat) (r : Kd)
  | node (lo len k n w : Nat) (t r : Kd)
def Kd.paths (t : Kd) : Nat → Nat → List (List Cu) :=
  Kd.rec (motive := fun _ => Nat → Nat → List (List Cu)) (fun _ _ => [])
    (fun lo len k _ ih n w => [⟨n, w, lo, len, k⟩] :: ih n w)
    (fun lo len k n' w' _ _ it ir n w => (it n' w').map (fun p => ⟨n, w, lo, len, k⟩ :: p) ++ ir n w) t
/-- the parts cover the lanes from `at` to `2 ^ w - 1` -/
def Kd.chk (kn km : Nat) (t : Kd) : Nat → Nat → Bool :=
  Kd.rec (motive := fun _ => Nat → Nat → Bool) (fun w at' => Nat.ble (Nat.pow 2 w) at')
    (fun lo len k _ ih w at' => and (and (Nat.ble lo at') (and (Nat.ble len (Nat.pow 2 k)) (and (Nat.ble kn k) (Nat.ble k km)))) (ih w (Nat.add lo len)))
    (fun lo len k n' w' _ _ it ir w at' => and (and (Nat.ble lo at') (and (Nat.ble len (Nat.pow 2 k)) (and (Nat.ble kn k) (Nat.ble k km)))) (and (it w' 0) (ir w (Nat.add lo len)))) t
/-- a statement for all members of a list, as a chain of `∧` -/
def AllL {α : Type} (p : α → Prop) (l : List α) : Prop := List.rec (motive := fun _ => Prop) True (fun a _ ih => p a ∧ ih) l
end T25.Lane
