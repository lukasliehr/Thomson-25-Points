module
public import T25.LaneMove
/-! Lanes for the pruned search over triangulations, part 3: one iteration. Definitions only. -/
@[expose] public noncomputable section
namespace T25.Lane
set_option linter.unusedVariables false
/-! ## settle: forced degrees of the lanes without choices -/
/-- lanes whose number of missing vertices of degree `4 + h` is positive -/
def qp (O qn h : Nat) : Nat := sp O (Nat.add (Nat.mul 8 h) 7) qn
def settle1 (O : Nat) (s : PL) (F4 F5 F6 F7 bad : Nat) : PL :=
  (fun q1 => (fun al => { s with qq := Nat.land (Nat.xor q1 (Nat.mul 2155905152 O)) al, l2 := Nat.lor s.l2 (Nat.lor (Nat.lor F4 F5) (Nat.lor F6 F7)), l1 := Nat.lor s.l1 (Nat.lor F6 F7), l0 := Nat.lor s.l0 (Nat.lor F5 F7), o1 := Nat.land s.o1 al, u := Nat.land s.u al, p := Nat.land s.p al, x := Nat.land s.x al })
    (nt O (nz O (Nat.lor bad (Nat.shiftRight (Nat.xor (Nat.land q1 (Nat.mul 2155905152 O)) (Nat.mul 2155905152 O)) 1)))))
    (Nat.sub (Nat.lor s.qq (Nat.mul 2155905152 O)) (Nat.lor (Nat.lor (pc O F4) (Nat.shiftLeft (pc O F5) 8)) (Nat.lor (Nat.shiftLeft (pc O F6) 16) (Nat.shiftLeft (pc O F7) 24))))
def settle (O : Nat) (s : PL) : PL :=
  (fun fr unk cu qn => (fun g5 g6 => (fun g7 => (fun o4 o5 o6 o7 =>
      settle1 O s (Nat.land fr (Nat.lor (dif o4 (Nat.lor o5 (Nat.lor o6 o7))) (dif (Nat.land cu s.k2) (Nat.lor s.k1 s.k0))))
        (Nat.land fr (Nat.lor (dif o5 (Nat.lor o4 (Nat.lor o6 o7))) (dif (Nat.land cu g5) s.k1)))
        (Nat.land fr (Nat.lor (dif o6 (Nat.lor o4 (Nat.lor o5 o7))) (dif (Nat.land cu g6) s.k0)))
        (Nat.land fr (Nat.lor (dif o7 (Nat.lor o4 (Nat.lor o5 o6))) (Nat.land cu g7)))
        (Nat.land fr (Nat.lor (dif unk (Nat.lor (Nat.lor o4 o5) (Nat.lor o6 o7))) (dif cu s.k2))))
      (dif (Nat.land unk (qp O qn 0)) g5) (dif (Nat.land unk (qp O qn 1)) g6) (dif (Nat.land unk (qp O qn 2)) g7) (Nat.land unk (qp O qn 3)))
      (Nat.land g6 s.k0)) (Nat.land s.k2 (Nat.lor s.k1 s.k0)) (Nat.land s.k2 s.k1))
    (nt O (nz O s.x)) (dif s.o1 s.l2) (dif (dif s.u s.l2) s.o1) (Nat.add s.qq (Nat.mul 2139062143 O))

/-! ## prices -/
def price2 (O : Nat) (s : PL) (v ok w0 c1 : Nat) : PL :=
  (fun z0 z1 => (fun al => { s with b0 := Nat.land z0 (Nat.mul 2147450879 O), b1 := Nat.land z1 (Nat.mul 2147450879 O), p := Nat.land (dif s.p (Nat.land v ok)) al, o1 := Nat.land s.o1 al, u := Nat.land s.u al, x := Nat.land s.x al })
      (nt O (nz O (Nat.shiftRight (Nat.xor (Nat.land (Nat.land z0 z1) (Nat.mul 2147516416 O)) (Nat.mul 2147516416 O)) 1))))
    (Nat.sub (Nat.lor s.b0 (Nat.mul 2147516416 O)) (Nat.land ok (Nat.lor w0 (Nat.shiftLeft (Nat.land c1 (Nat.mul 32767 O)) 16))))
    (Nat.sub (Nat.lor s.b1 (Nat.mul 2147516416 O)) (Nat.land ok (Nat.land (Nat.shiftRight c1 16) (Nat.mul 32767 O))))
/-- two passes of the look-up -/
def price1 (O k B : Nat) (C : Tab) (s : PL) (v Nv rq key : Nat) : PL :=
  (fun wm a => (fun g => (fun rq2 => (fun e => (fun g2 => price2 O s v (Nat.lor g g2) (Nat.land wm (Nat.land (Nat.shiftRight (Nat.lor (Nat.land a.1 g) (Nat.land e.1 g2)) 16) (Nat.mul 32767 O)))
          (Nat.lor (Nat.land a.2 g) (Nat.land e.2 g2)))
        (dif rq2 (nz O (Nat.land (Nat.xor e.1 key) (Nat.mul 65535 O))))) (look O k B C rq2 key)) (dif rq g))
      (dif rq (nz O (Nat.land (Nat.xor a.1 key) (Nat.mul 65535 O)))))
    (Nat.lor (nz O (Nat.land v (Nat.mul 508 O))) (nt O (nz O (Nat.land Nv (Nat.land s.l1 s.l0))))) (look O k B C rq key)
def price (O k B : Nat) (C : Tab) (s : PL) : PL :=
  (fun rd => (fun v => (fun Nv f1 f0 => price1 O k B C s v Nv (nz O rd) (keyW O (fun x => Nat.lor (s.q x) (s.t x)) s.l1 s.l0 Nv f1 f0))
      (sel O s.q v) (fl O (Nat.land s.l1 v)) (fl O (Nat.land s.l0 v))) (lwb O rd)) (dif (Nat.land s.p s.l2) (sel O s.q (dif s.u s.l2)))

/-! ## the next dart and its third vertices -/
def choose3 (O : Nat) (s : PL) (R0 R1 CL A B Qa Ta Qb Tb : Nat) : PL × Nat × Nat :=
  (fun Na Nb OA OB ra rb ca cb fr => (fun badA badB cc => (fun ca1 M => (fun nw => ({ s with a := mux fr A s.a, b := mux fr B s.b, na := mux fr Na s.na, nb := mux fr Nb s.nb, x := Nat.lor s.x nw }, nw, Nat.land (Nat.land M s.o2) fr))
        (Nat.land fr (Nat.lor (Nat.lor M (Nat.lor (Nat.land (dif (Nat.land ca1 OB) (Nat.lor R0 badA)) (Nat.land ra cb))
            (Nat.land (dif (dif (Nat.land cc OA) Nb) (Nat.lor R0 badB)) (Nat.land rb ca))))
          (Nat.lor (Nat.land (Nat.land (Nat.land cc OA) (Nat.land OB CL)) (Nat.land ca cb)) (Nat.land (Nat.land (Nat.add s.u (Nat.mul 2 O)) (Nat.mul 67108862 O)) (Nat.land ra rb))))))
      (dif cc Na) (Nat.land (dif (dif (dif cc Na) Nb) (Nat.lor (Nat.lor R0 R1) (Nat.lor badA badB))) (Nat.land ra rb)))
    (Nat.lor (sel O s.q (dif Ta B)) (sel O s.t (dif Na B))) (Nat.lor (sel O s.q (dif Nb A)) (sel O s.t (dif Qb A))) (dif s.o1 (Nat.lor A B)))
  (Nat.lor Qa Ta) (Nat.lor Qb Tb) (dif Qa Ta) (dif Tb Qb) (nz O (dif A R0)) (nz O (dif B R0)) (nz O (Nat.land A CL)) (nz O (Nat.land B CL)) (nt O (nz O s.x))
def choose2 (O : Nat) (s : PL) (R0 R1 CL A : Nat) : PL × Nat × Nat :=
  (fun Qa Ta => (fun B => choose3 O s R0 R1 CL A B Qa Ta (sel O s.q B) (sel O s.t B)) (lwb O (dif Ta Qa))) (sel O s.q A) (sel O s.t A)
def choose1 (O : Nat) (s : PL) (R0 R1 R2 q4 q5 q6 q7 : Nat) : PL × Nat × Nat :=
  choose2 O s R0 R1 (Nat.lor (Nat.lor s.o2 (Nat.land s.l2 R0)) (Nat.land (dif s.k2 s.l2)
      (Nat.lor (Nat.lor (dif q4 (Nat.lor s.k1 s.k0)) (dif (Nat.land q5 s.k0) s.k1)) (Nat.lor (dif (Nat.land q6 s.k1) s.k0) (Nat.land q7 (Nat.land s.k1 s.k0))))))
    (lwb O ((fun s0 s1 s2 => mux (nz O s0) s0 (mux (nz O s1) s1 (mux (nz O s2) s2 s.o1))) (Nat.land s.o1 R0) (Nat.land s.o1 R1) (Nat.land s.o1 R2)))
def choose (O : Nat) (s : PL) : PL × Nat × Nat :=
  (fun qn => (fun q4 q5 q6 q7 => (fun L1 L0 => (fun b0 r0 => (fun r1 b1 => (fun h => choose1 O s (dif h (Nat.lor r0 r1)) (dif (Nat.land h r0) r1) (dif (Nat.land h r1) r0) q4 q5 q6 q7) (Nat.xor s.k2 b1))
        (Nat.xor (Nat.xor L1 s.k1) b0) (Nat.lor (dif (Nat.lor s.k1 b0) L1) (Nat.land s.k1 b0)))
      (dif s.k0 L0) (Nat.xor L0 s.k0))
      (Nat.lor s.l1 (dif (Nat.lor q7 q6) s.l2)) (Nat.lor s.l0 (dif (Nat.lor q7 (dif q5 q6)) s.l2)))
    (qp O qn 0) (qp O qn 1) (qp O qn 2) (qp O qn 3)) (Nat.add s.qq (Nat.mul 2139062143 O))

/-! ## one step for the lanes with exactly one choice -/
def apply3 (O : Nat) (s : PL) (A B C A' B' na nb : Nat) : PL :=
  (fun e1 e2 d => (fun t0 k0 => (fun t1 k1 => (fun s0 => (fun r2 => (fun cl i => { s with q := fun i => Nat.lor (s.q i) (Nat.lor (Nat.land (sp O i A) B') (Nat.lor (Nat.land (sp O i B) C) (Nat.land (sp O i C) A'))), t := fun i => Nat.lor (s.t i) (Nat.lor (Nat.land (sp O i A) C) (Nat.lor (Nat.land (sp O i B) A') (Nat.land (sp O i C) B'))), o1 := Nat.lor (Nat.xor s.o1 cl) i, o2 := Nat.lor (Nat.xor s.o2 r2) (Nat.land i s.o1), k2 := Nat.xor (Nat.xor s.k2 t1) (Nat.land k1 s0), k1 := Nat.xor k1 s0, k0 := Nat.xor k0 e2, u := Nat.lor s.u C, p := Nat.lor s.p cl, x := Nat.xor s.x C })
      (Nat.xor d r2) (Nat.land C (Nat.land na nb))) (Nat.land d s.o2)) (Nat.land k0 e2)) (Nat.land s.k1 t0) (Nat.xor s.k1 t0)) (Nat.land s.k0 e1) (Nat.xor s.k0 e1))
  (Nat.lor (Nat.land na (Nat.lor A' C)) (Nat.land nb B')) (Nat.land nb C) (Nat.lor (dif A' na) (Nat.lor (dif B' nb) (dif (dif C na) nb)))
def apply2 (O : Nat) (s : PL) (C : Nat) : PL :=
  (fun av => apply3 O s s.a s.b C (Nat.land s.a av) (Nat.land s.b av) (nt O (nz O (Nat.land C s.na))) (nt O (nz O (Nat.land C s.nb)))) (nz O C)
def apply1 (O : Nat) (s : PL) : PL := apply2 O s (dif s.x (nz O (rst O s.x)))

/-! ## one iteration -/
/-- lanes in use, as a number -/
def cnt (O X : Nat) : Nat := Nat.mod (fl O X) 4294967295
def suml (X : Nat) : Nat := Nat.mod X 4294967295
/-- finished lanes: all 25 labels, no open dart. They go to `F` as soon as all their stars are priced (`p = 0`) and the place in `F` is free. -/
def fins (O : Nat) (s : PL) : Nat := nt O (nz O (Nat.lor (Nat.xor s.u (Nat.mul 67108862 O)) s.o1))
/-- what one iteration gives: the four pools, new nodes, error flag -/
structure It where
  P : PL
  Z : PL
  A : PL
  F : FF
  nd : Nat
  er : Nat
def step2 (O d0 d1 d2 nd er : Nat) (P Z A : PL) (F : FF) : It :=
  (fun g1 => (fun g2 => (fun g3 => (fun g4 => ⟨apply1 O g4.1, g4.2, g2.2, F, nd, er⟩)
      (take O (fun X => Nat.shiftLeft X d1) (fun X => Nat.shiftRight X d1) g3.1 g3.2))
      (take O (fun X => Nat.shiftRight X d0) (fun X => Nat.shiftLeft X d0) g2.1 Z))
      (give O (fun X => Nat.shiftLeft X d2) (fun X => Nat.shiftRight X d2) g1.1 g1.2))
    (give O (fun X => X) (fun X => X) P A)
def step1 (O d0 d1 d2 : Nat) (P Z A : PL) (F : FF) : It :=
  (fun fm c => (fun tk => (fun g => step2 O d0 d1 d2 (suml (pc O c.2.1)) c.2.2 g.1 Z A g.2) (out O c.1 F tk (Nat.lor (nz O c.1.x) (dif fm tk)))) (Nat.land fm (Nat.land (nt O (nz O F.u)) (nt O (nz O P.p))))) (fins O P) (choose O P)
def step (O k B : Nat) (C : Tab) (d0 d1 d2 : Nat) (P Z A : PL) (F : FF) : It := step1 O d0 d1 d2 (price O k B C (settle O P)) Z A F
end T25.Lane
