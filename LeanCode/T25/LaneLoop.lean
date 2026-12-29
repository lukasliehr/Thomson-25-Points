module
public import T25.LaneStep
/-! Lanes for the pruned search over triangulations, part 4: flat pools (all words as fields) and the loop over iterations, pools and widths. Definitions only. -/
@[expose] public noncomputable section
namespace T25.Lane
set_option linter.unusedVariables false
def nthL (l : List Nat) (i : Nat) : Nat := List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun a _ ih i => Nat.rec a (fun j _ => ih j) i) l i
structure FL where
  q1 : Nat
  q2 : Nat
  q3 : Nat
  q4 : Nat
  q5 : Nat
  q6 : Nat
  q7 : Nat
  q8 : Nat
  q9 : Nat
  q10 : Nat
  q11 : Nat
  q12 : Nat
  q13 : Nat
  q14 : Nat
  q15 : Nat
  q16 : Nat
  q17 : Nat
  q18 : Nat
  q19 : Nat
  q20 : Nat
  q21 : Nat
  q22 : Nat
  q23 : Nat
  q24 : Nat
  q25 : Nat
  t1 : Nat
  t2 : Nat
  t3 : Nat
  t4 : Nat
  t5 : Nat
  t6 : Nat
  t7 : Nat
  t8 : Nat
  t9 : Nat
  t10 : Nat
  t11 : Nat
  t12 : Nat
  t13 : Nat
  t14 : Nat
  t15 : Nat
  t16 : Nat
  t17 : Nat
  t18 : Nat
  t19 : Nat
  t20 : Nat
  t21 : Nat
  t22 : Nat
  t23 : Nat
  t24 : Nat
  t25 : Nat
  o1 : Nat
  o2 : Nat
  l2 : Nat
  l1 : Nat
  l0 : Nat
  k2 : Nat
  k1 : Nat
  k0 : Nat
  qq : Nat
  u : Nat
  p : Nat
  b0 : Nat
  b1 : Nat
  a : Nat
  b : Nat
  na : Nat
  nb : Nat
  x : Nat
structure GL where
  q1 : Nat
  q2 : Nat
  q3 : Nat
  q4 : Nat
  q5 : Nat
  q6 : Nat
  q7 : Nat
  q8 : Nat
  q9 : Nat
  q10 : Nat
  q11 : Nat
  q12 : Nat
  q13 : Nat
  q14 : Nat
  q15 : Nat
  q16 : Nat
  q17 : Nat
  q18 : Nat
  q19 : Nat
  q20 : Nat
  q21 : Nat
  q22 : Nat
  q23 : Nat
  q24 : Nat
  q25 : Nat
  l1 : Nat
  l0 : Nat
  p : Nat
  b0 : Nat
  b1 : Nat
  u : Nat
def FL.pl (s : FL) : PL := ⟨fun i => nthL [0, s.q1, s.q2, s.q3, s.q4, s.q5, s.q6, s.q7, s.q8, s.q9, s.q10, s.q11, s.q12, s.q13, s.q14, s.q15, s.q16, s.q17, s.q18, s.q19, s.q20, s.q21, s.q22, s.q23, s.q24, s.q25] i, fun i => nthL [0, s.t1, s.t2, s.t3, s.t4, s.t5, s.t6, s.t7, s.t8, s.t9, s.t10, s.t11, s.t12, s.t13, s.t14, s.t15, s.t16, s.t17, s.t18, s.t19, s.t20, s.t21, s.t22, s.t23, s.t24, s.t25] i, s.o1, s.o2, s.l2, s.l1, s.l0, s.k2, s.k1, s.k0, s.qq, s.u, s.p, s.b0, s.b1, s.a, s.b, s.na, s.nb, s.x⟩
def PL.fl (s : PL) : FL := ⟨s.q (nat_lit 1), s.q (nat_lit 2), s.q (nat_lit 3), s.q (nat_lit 4), s.q (nat_lit 5), s.q (nat_lit 6), s.q (nat_lit 7), s.q (nat_lit 8), s.q (nat_lit 9), s.q (nat_lit 10), s.q (nat_lit 11), s.q (nat_lit 12), s.q (nat_lit 13), s.q (nat_lit 14), s.q (nat_lit 15), s.q (nat_lit 16), s.q (nat_lit 17), s.q (nat_lit 18), s.q (nat_lit 19), s.q (nat_lit 20), s.q (nat_lit 21), s.q (nat_lit 22), s.q (nat_lit 23), s.q (nat_lit 24), s.q (nat_lit 25), s.t (nat_lit 1), s.t (nat_lit 2), s.t (nat_lit 3), s.t (nat_lit 4), s.t (nat_lit 5), s.t (nat_lit 6), s.t (nat_lit 7), s.t (nat_lit 8), s.t (nat_lit 9), s.t (nat_lit 10), s.t (nat_lit 11), s.t (nat_lit 12), s.t (nat_lit 13), s.t (nat_lit 14), s.t (nat_lit 15), s.t (nat_lit 16), s.t (nat_lit 17), s.t (nat_lit 18), s.t (nat_lit 19), s.t (nat_lit 20), s.t (nat_lit 21), s.t (nat_lit 22), s.t (nat_lit 23), s.t (nat_lit 24), s.t (nat_lit 25), s.o1, s.o2, s.l2, s.l1, s.l0, s.k2, s.k1, s.k0, s.qq, s.u, s.p, s.b0, s.b1, s.a, s.b, s.na, s.nb, s.x⟩
def GL.ff (s : GL) : FF := ⟨fun i => nthL [0, s.q1, s.q2, s.q3, s.q4, s.q5, s.q6, s.q7, s.q8, s.q9, s.q10, s.q11, s.q12, s.q13, s.q14, s.q15, s.q16, s.q17, s.q18, s.q19, s.q20, s.q21, s.q22, s.q23, s.q24, s.q25] i, s.l1, s.l0, s.p, s.b0, s.b1, s.u⟩
def FF.gl (s : FF) : GL := ⟨s.q (nat_lit 1), s.q (nat_lit 2), s.q (nat_lit 3), s.q (nat_lit 4), s.q (nat_lit 5), s.q (nat_lit 6), s.q (nat_lit 7), s.q (nat_lit 8), s.q (nat_lit 9), s.q (nat_lit 10), s.q (nat_lit 11), s.q (nat_lit 12), s.q (nat_lit 13), s.q (nat_lit 14), s.q (nat_lit 15), s.q (nat_lit 16), s.q (nat_lit 17), s.q (nat_lit 18), s.q (nat_lit 19), s.q (nat_lit 20), s.q (nat_lit 21), s.q (nat_lit 22), s.q (nat_lit 23), s.q (nat_lit 24), s.q (nat_lit 25), s.l1, s.l0, s.p, s.b0, s.b1, s.u⟩
def FL.zero : FL := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def GL.zero : GL := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
/-- what one iteration gives: pools, lanes in use, new nodes, error word -/
structure Io where
  P : FL
  Z : FL
  A : FL
  F : GL
  oP : Nat
  oZ : Nat
  oA : Nat
  oF : Nat
  nd : Nat
  er : Nat
def It.io (O : Nat) (r : It) : Io := ⟨r.P.fl, r.Z.fl, r.A.fl, r.F.gl, cnt O r.P.u, cnt O r.Z.u, cnt O r.A.u, cnt O r.F.u, r.nd, r.er⟩

/-! ## the agenda -/
def frc {α : Type} (n : Nat) (f : Nat → α) : α := Nat.rec (f 0) (fun m _ => f (Nat.succ m)) n
def ite' {α : Type} (b : Bool) (t e : α) : α := Bool.rec e t b
/-- waiting pools -/
inductive Lp where
  | nil
  | cons (z : FL) (r : Lp)
/-- result: iterations, nodes, finished lanes that are not excluded, errors, 1 = the search is complete -/
structure Rt where
  it : Nat
  nd : Nat
  fi : Nat
  er : Nat
  ok : Nat
/-- policy numbers in 1/16 (only for the speed); widths `kn .. km` -/
structure Pol where
  kn : Nat
  km : Nat
  ww : Nat
  fw : Nat
  ha : Nat
  ls : Nat
  hf : Nat
def FL.fold (k : Nat) (s : FL) : FL := (T25.Lane.fold (ones k) (Nat.mul 4294967295 (ones (Nat.pred k))) (Nat.shiftLeft 16 k) s.pl).fl
def hi (k : Nat) (s : FL) : Nat := Nat.shiftRight s.u (Nat.shiftLeft 16 k)
/-- `I` = one iteration, `E` = test of the finished lanes (0 = all excluded), `T` = what is done after `f` iterations -/
def Tl : Type := Nat → FL → FL → FL → GL → Lp → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Rt
def loop (I : Nat → Nat → Nat → FL → FL → FL → GL → Io) (E : Nat → GL → Nat) (C : Pol) (T : Tl) (f : Nat) : Tl :=
  Nat.rec (motive := fun _ => Nat → FL → FL → FL → GL → Lp → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Rt)
    T
    (fun _ ih k P Z A F L oP oZ oA oF it nd fi er =>
      ite' (Nat.beq (Nat.lor P.u (Nat.lor Z.u A.u)) 0)
        (Lp.rec (motive := fun _ => Rt) ⟨it, nd, Nat.add fi (E k F), er, 1⟩ (fun z r _ => ih k P z A F r 0 (cnt (ones k) z.u) 0 oF it nd fi er) L)
        ((fun go => ite' (and (Nat.ble (Nat.succ k) C.km) (Nat.ble (Nat.mul C.ww (Nat.shiftLeft 1 k)) (Nat.mul 16 (Nat.add oP (Nat.add oZ oA)))))
            (frc (Nat.succ k) fun k => go k P Z A F fi oF)
            (ite' (and (and (Nat.ble (Nat.succ C.kn) k) (Lp.rec (motive := fun _ => Bool) true (fun _ _ _ => false) L)) (Nat.ble (Nat.mul 16 (Nat.add oP (Nat.add oZ oA))) (Nat.mul C.fw (Nat.shiftLeft 1 k))))
              ((fun P Z A => ite' (Nat.beq (Nat.lor (hi k P) (Nat.lor (hi k Z) (hi k A))) 0) (frc (Nat.pred k) fun k => frc (Nat.add fi (E (Nat.succ k) F)) fun fi => go k P Z A GL.zero fi 0) (go k P Z A F fi oF)) (P.fold k) (Z.fold k) (A.fold k))
              (go k P Z A F fi oF)))
          (fun k P Z A F fi oF => (fun run => ite' (Nat.ble (Nat.succ (Nat.mul C.ha (Nat.shiftLeft 1 k))) (Nat.mul 16 oA))
              (ite' (Nat.ble (Nat.mul C.ls (Nat.shiftLeft 1 k)) (Nat.mul 16 oZ)) (run Z FL.zero (Lp.cons A L)) (run A Z L))
              (ite' (Nat.ble (Nat.mul C.ls (Nat.shiftLeft 1 k)) (Nat.mul 16 oZ)) (run Z A L)
                (Lp.rec (motive := fun _ => Rt) (ite' (Nat.ble oA oZ) (run Z A L) (run A Z L))
                  (fun z r _ => (fun m => (fun Z A => ite' (Nat.beq Z.u 0) (run z A r) (run Z A L)) m.1.fl m.2.fl) (merge (ones k) Z.pl A.pl)) L)))
            (fun Z A L => (fun r => frc (Nat.succ it) fun it => frc (Nat.add nd r.nd) fun nd => frc (Nat.lor er r.er) fun er => frc r.oP fun oP => frc r.oZ fun oZ => frc r.oA fun oA => frc r.oF fun oF =>
                ite' (or (Nat.ble (Nat.mul C.hf (Nat.shiftLeft 1 k)) (Nat.mul 16 oF)) (Nat.beq r.nd 0)) (frc (Nat.add fi (E k r.F)) fun fi => ih k r.P r.Z r.A GL.zero L oP oZ oA 0 it nd fi er)
                  (ih k r.P r.Z r.A r.F L oP oZ oA oF it nd fi er)) (I k (ones k) it P Z A F))))) f
/-- the fuel is used up: not complete -/
def stop : Tl := fun k P Z A F L oP oZ oA oF it nd fi er => ⟨it, nd, fi, er, 0⟩
/-- complete, nothing left, no error -/
def Rt.good (r : Rt) : Bool := and (Nat.beq r.ok 1) (and (Nat.beq r.fi 0) (Nat.beq r.er 0))
/-! ## units -/
/-- the lanes `l` with `l % 2 ^ m = j`, `k - m = n` -/
def mask (m j n : Nat) : Nat :=
  Nat.shiftLeft (Nat.mul 4294967295 (Nat.rec 1 (fun i o => Nat.lor o (Nat.shiftLeft o (Nat.shiftLeft 32 (Nat.add m i)))) n)) (Nat.mul 32 j)
def FL.keep (M : Nat) (s : FL) : FL := (T25.Lane.keep M s.pl).fl
def Lp.keep (M : Nat) (L : Lp) : Lp := Lp.rec .nil (fun z _ ih => .cons (z.keep M) ih) L
/-- unit `j` of `2 ^ m`: after `n` iterations only the lanes of the unit go on, for `f` iterations; the finished lanes stay in every unit -/
def runU (I : Nat → Nat → Nat → FL → FL → FL → GL → Io) (E : Nat → GL → Nat) (C : Pol) (n f m j k : Nat) (P : FL) : Rt :=
  loop I E C (fun k P Z A F L oP oZ oA oF it nd fi er =>
    (fun M => (fun P Z A => frc (cnt (ones k) P.u) fun oP => frc (cnt (ones k) Z.u) fun oZ => frc (cnt (ones k) A.u) fun oA => loop I E C stop f k P Z A F (L.keep M) oP oZ oA oF it nd fi er) (P.keep M) (Z.keep M) (A.keep M))
      (mask m j (Nat.sub k m))) n k P FL.zero FL.zero GL.zero .nil (cnt (ones k) P.u) 0 0 0 0 0 0 0
end T25.Lane
