module
public import T25.FinLane
public import T25.LaneLoop
public import CAPNumeral.Unroll
public meta import T25.LaneRfl
/-! The test of finished hulls in lanes, part 2: the walk through the cliques without loops. `krfl` = the kernel checks that it is the same term. -/
@[expose] public noncomputable section
namespace T25.Lane.Hl
open CAP.Transport
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
/-- the type of `one` -/
abbrev OneT : Type := (Nat → Nat) → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat) → Nat
def nthO (l : List OneT) (i : Nat) : OneT := List.rec (motive := fun _ => Nat → OneT) (fun _ => fun _ _ _ _ _ _ _ _ _ _ => 0) (fun a _ ih i => Nat.rec a (fun j _ => ih j) i) l i
def oneU1 (O Q2 Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10 Q11 Q12 Q13 Q14 Q15 Q16 Q17 Q18 Q19 Q20 Q21 Q22 Q23 Q24 Q25 N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : Nat :=
  unroll% [sp, fl, nz, nt, rst, lwb, dif, sF, srt, key3, kO, keyF, oneF, nthL, OfNat.ofNat, instOfNatNat] oneF O 1 (fun i => nthL [0, 0, Q2, Q3, Q4, Q5, Q6, Q7, Q8, Q9, Q10, Q11, Q12, Q13, Q14, Q15, Q16, Q17, Q18, Q19, Q20, Q21, Q22, Q23, Q24, Q25] i) N L a1 a0 b1 b0 P K f
theorem oneU1_eq (Q : Nat → Nat) (O N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : oneU1 O (Q 2) (Q 3) (Q 4) (Q 5) (Q 6) (Q 7) (Q 8) (Q 9) (Q 10) (Q 11) (Q 12) (Q 13) (Q 14) (Q 15) (Q 16) (Q 17) (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25) N L a1 a0 b1 b0 P K f = oneF O 1 Q N L a1 a0 b1 b0 P K f := by krfl
def oneU2 (O Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10 Q11 Q12 Q13 Q14 Q15 Q16 Q17 Q18 Q19 Q20 Q21 Q22 Q23 Q24 Q25 N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : Nat :=
  unroll% [sp, fl, nz, nt, rst, lwb, dif, sF, srt, key3, kO, keyF, oneF, nthL, OfNat.ofNat, instOfNatNat] oneF O 2 (fun i => nthL [0, 0, 0, Q3, Q4, Q5, Q6, Q7, Q8, Q9, Q10, Q11, Q12, Q13, Q14, Q15, Q16, Q17, Q18, Q19, Q20, Q21, Q22, Q23, Q24, Q25] i) N L a1 a0 b1 b0 P K f
theorem oneU2_eq (Q : Nat → Nat) (O N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : oneU2 O (Q 3) (Q 4) (Q 5) (Q 6) (Q 7) (Q 8) (Q 9) (Q 10) (Q 11) (Q 12) (Q 13) (Q 14) (Q 15) (Q 16) (Q 17) (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25) N L a1 a0 b1 b0 P K f = oneF O 2 Q N L a1 a0 b1 b0 P K f := by krfl
def oneU3 (O Q4 Q5 Q6 Q7 Q8 Q9 Q10 Q11 Q12 Q13 Q14 Q15 Q16 Q17 Q18 Q19 Q20 Q21 Q22 Q23 Q24 Q25 N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : Nat :=
  unroll% [sp, fl, nz, nt, rst, lwb, dif, sF, srt, key3, kO, keyF, oneF, nthL, OfNat.ofNat, instOfNatNat] oneF O 3 (fun i => nthL [0, 0, 0, 0, Q4, Q5, Q6, Q7, Q8, Q9, Q10, Q11, Q12, Q13, Q14, Q15, Q16, Q17, Q18, Q19, Q20, Q21, Q22, Q23, Q24, Q25] i) N L a1 a0 b1 b0 P K f
theorem oneU3_eq (Q : Nat → Nat) (O N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : oneU3 O (Q 4) (Q 5) (Q 6) (Q 7) (Q 8) (Q 9) (Q 10) (Q 11) (Q 12) (Q 13) (Q 14) (Q 15) (Q 16) (Q 17) (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25) N L a1 a0 b1 b0 P K f = oneF O 3 Q N L a1 a0 b1 b0 P K f := by krfl
def oneU4 (O Q5 Q6 Q7 Q8 Q9 Q10 Q11 Q12 Q13 Q14 Q15 Q16 Q17 Q18 Q19 Q20 Q21 Q22 Q23 Q24 Q25 N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : Nat :=
  unroll% [sp, fl, nz, nt, rst, lwb, dif, sF, srt, key3, kO, keyF, oneF, nthL, OfNat.ofNat, instOfNatNat] oneF O 4 (fun i => nthL [0, 0, 0, 0, 0, Q5, Q6, Q7, Q8, Q9, Q10, Q11, Q12, Q13, Q14, Q15, Q16, Q17, Q18, Q19, Q20, Q21, Q22, Q23, Q24, Q25] i) N L a1 a0 b1 b0 P K f
theorem oneU4_eq (Q : Nat → Nat) (O N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : oneU4 O (Q 5) (Q 6) (Q 7) (Q 8) (Q 9) (Q 10) (Q 11) (Q 12) (Q 13) (Q 14) (Q 15) (Q 16) (Q 17) (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25) N L a1 a0 b1 b0 P K f = oneF O 4 Q N L a1 a0 b1 b0 P K f := by krfl
def oneU5 (O Q6 Q7 Q8 Q9 Q10 Q11 Q12 Q13 Q14 Q15 Q16 Q17 Q18 Q19 Q20 Q21 Q22 Q23 Q24 Q25 N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : Nat :=
  unroll% [sp, fl, nz, nt, rst, lwb, dif, sF, srt, key3, kO, keyF, oneF, nthL, OfNat.ofNat, instOfNatNat] oneF O 5 (fun i => nthL [0, 0, 0, 0, 0, 0, Q6, Q7, Q8, Q9, Q10, Q11, Q12, Q13, Q14, Q15, Q16, Q17, Q18, Q19, Q20, Q21, Q22, Q23, Q24, Q25] i) N L a1 a0 b1 b0 P K f
theorem oneU5_eq (Q : Nat → Nat) (O N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : oneU5 O (Q 6) (Q 7) (Q 8) (Q 9) (Q 10) (Q 11) (Q 12) (Q 13) (Q 14) (Q 15) (Q 16) (Q 17) (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25) N L a1 a0 b1 b0 P K f = oneF O 5 Q N L a1 a0 b1 b0 P K f := by krfl
def oneU6 (O Q7 Q8 Q9 Q10 Q11 Q12 Q13 Q14 Q15 Q16 Q17 Q18 Q19 Q20 Q21 Q22 Q23 Q24 Q25 N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : Nat :=
  unroll% [sp, fl, nz, nt, rst, lwb, dif, sF, srt, key3, kO, keyF, oneF, nthL, OfNat.ofNat, instOfNatNat] oneF O 6 (fun i => nthL [0, 0, 0, 0, 0, 0, 0, Q7, Q8, Q9, Q10, Q11, Q12, Q13, Q14, Q15, Q16, Q17, Q18, Q19, Q20, Q21, Q22, Q23, Q24, Q25] i) N L a1 a0 b1 b0 P K f
theorem oneU6_eq (Q : Nat → Nat) (O N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : oneU6 O (Q 7) (Q 8) (Q 9) (Q 10) (Q 11) (Q 12) (Q 13) (Q 14) (Q 15) (Q 16) (Q 17) (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25) N L a1 a0 b1 b0 P K f = oneF O 6 Q N L a1 a0 b1 b0 P K f := by krfl
def oneU7 (O Q8 Q9 Q10 Q11 Q12 Q13 Q14 Q15 Q16 Q17 Q18 Q19 Q20 Q21 Q22 Q23 Q24 Q25 N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : Nat :=
  unroll% [sp, fl, nz, nt, rst, lwb, dif, sF, srt, key3, kO, keyF, oneF, nthL, OfNat.ofNat, instOfNatNat] oneF O 7 (fun i => nthL [0, 0, 0, 0, 0, 0, 0, 0, Q8, Q9, Q10, Q11, Q12, Q13, Q14, Q15, Q16, Q17, Q18, Q19, Q20, Q21, Q22, Q23, Q24, Q25] i) N L a1 a0 b1 b0 P K f
theorem oneU7_eq (Q : Nat → Nat) (O N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : oneU7 O (Q 8) (Q 9) (Q 10) (Q 11) (Q 12) (Q 13) (Q 14) (Q 15) (Q 16) (Q 17) (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25) N L a1 a0 b1 b0 P K f = oneF O 7 Q N L a1 a0 b1 b0 P K f := by krfl
def oneU8 (O Q9 Q10 Q11 Q12 Q13 Q14 Q15 Q16 Q17 Q18 Q19 Q20 Q21 Q22 Q23 Q24 Q25 N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : Nat :=
  unroll% [sp, fl, nz, nt, rst, lwb, dif, sF, srt, key3, kO, keyF, oneF, nthL, OfNat.ofNat, instOfNatNat] oneF O 8 (fun i => nthL [0, 0, 0, 0, 0, 0, 0, 0, 0, Q9, Q10, Q11, Q12, Q13, Q14, Q15, Q16, Q17, Q18, Q19, Q20, Q21, Q22, Q23, Q24, Q25] i) N L a1 a0 b1 b0 P K f
theorem oneU8_eq (Q : Nat → Nat) (O N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : oneU8 O (Q 9) (Q 10) (Q 11) (Q 12) (Q 13) (Q 14) (Q 15) (Q 16) (Q 17) (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25) N L a1 a0 b1 b0 P K f = oneF O 8 Q N L a1 a0 b1 b0 P K f := by krfl
def oneU9 (O Q10 Q11 Q12 Q13 Q14 Q15 Q16 Q17 Q18 Q19 Q20 Q21 Q22 Q23 Q24 Q25 N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : Nat :=
  unroll% [sp, fl, nz, nt, rst, lwb, dif, sF, srt, key3, kO, keyF, oneF, nthL, OfNat.ofNat, instOfNatNat] oneF O 9 (fun i => nthL [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, Q10, Q11, Q12, Q13, Q14, Q15, Q16, Q17, Q18, Q19, Q20, Q21, Q22, Q23, Q24, Q25] i) N L a1 a0 b1 b0 P K f
theorem oneU9_eq (Q : Nat → Nat) (O N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : oneU9 O (Q 10) (Q 11) (Q 12) (Q 13) (Q 14) (Q 15) (Q 16) (Q 17) (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25) N L a1 a0 b1 b0 P K f = oneF O 9 Q N L a1 a0 b1 b0 P K f := by krfl
def oneU10 (O Q11 Q12 Q13 Q14 Q15 Q16 Q17 Q18 Q19 Q20 Q21 Q22 Q23 Q24 Q25 N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : Nat :=
  unroll% [sp, fl, nz, nt, rst, lwb, dif, sF, srt, key3, kO, keyF, oneF, nthL, OfNat.ofNat, instOfNatNat] oneF O 10 (fun i => nthL [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, Q11, Q12, Q13, Q14, Q15, Q16, Q17, Q18, Q19, Q20, Q21, Q22, Q23, Q24, Q25] i) N L a1 a0 b1 b0 P K f
theorem oneU10_eq (Q : Nat → Nat) (O N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : oneU10 O (Q 11) (Q 12) (Q 13) (Q 14) (Q 15) (Q 16) (Q 17) (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25) N L a1 a0 b1 b0 P K f = oneF O 10 Q N L a1 a0 b1 b0 P K f := by krfl
def oneU11 (O Q12 Q13 Q14 Q15 Q16 Q17 Q18 Q19 Q20 Q21 Q22 Q23 Q24 Q25 N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : Nat :=
  unroll% [sp, fl, nz, nt, rst, lwb, dif, sF, srt, key3, kO, keyF, oneF, nthL, OfNat.ofNat, instOfNatNat] oneF O 11 (fun i => nthL [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, Q12, Q13, Q14, Q15, Q16, Q17, Q18, Q19, Q20, Q21, Q22, Q23, Q24, Q25] i) N L a1 a0 b1 b0 P K f
theorem oneU11_eq (Q : Nat → Nat) (O N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : oneU11 O (Q 12) (Q 13) (Q 14) (Q 15) (Q 16) (Q 17) (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25) N L a1 a0 b1 b0 P K f = oneF O 11 Q N L a1 a0 b1 b0 P K f := by krfl
def oneU12 (O Q13 Q14 Q15 Q16 Q17 Q18 Q19 Q20 Q21 Q22 Q23 Q24 Q25 N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : Nat :=
  unroll% [sp, fl, nz, nt, rst, lwb, dif, sF, srt, key3, kO, keyF, oneF, nthL, OfNat.ofNat, instOfNatNat] oneF O 12 (fun i => nthL [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, Q13, Q14, Q15, Q16, Q17, Q18, Q19, Q20, Q21, Q22, Q23, Q24, Q25] i) N L a1 a0 b1 b0 P K f
theorem oneU12_eq (Q : Nat → Nat) (O N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : oneU12 O (Q 13) (Q 14) (Q 15) (Q 16) (Q 17) (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25) N L a1 a0 b1 b0 P K f = oneF O 12 Q N L a1 a0 b1 b0 P K f := by krfl
def oneU13 (O Q14 Q15 Q16 Q17 Q18 Q19 Q20 Q21 Q22 Q23 Q24 Q25 N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : Nat :=
  unroll% [sp, fl, nz, nt, rst, lwb, dif, sF, srt, key3, kO, keyF, oneF, nthL, OfNat.ofNat, instOfNatNat] oneF O 13 (fun i => nthL [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, Q14, Q15, Q16, Q17, Q18, Q19, Q20, Q21, Q22, Q23, Q24, Q25] i) N L a1 a0 b1 b0 P K f
theorem oneU13_eq (Q : Nat → Nat) (O N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : oneU13 O (Q 14) (Q 15) (Q 16) (Q 17) (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25) N L a1 a0 b1 b0 P K f = oneF O 13 Q N L a1 a0 b1 b0 P K f := by krfl
def oneU14 (O Q15 Q16 Q17 Q18 Q19 Q20 Q21 Q22 Q23 Q24 Q25 N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : Nat :=
  unroll% [sp, fl, nz, nt, rst, lwb, dif, sF, srt, key3, kO, keyF, oneF, nthL, OfNat.ofNat, instOfNatNat] oneF O 14 (fun i => nthL [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, Q15, Q16, Q17, Q18, Q19, Q20, Q21, Q22, Q23, Q24, Q25] i) N L a1 a0 b1 b0 P K f
theorem oneU14_eq (Q : Nat → Nat) (O N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : oneU14 O (Q 15) (Q 16) (Q 17) (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25) N L a1 a0 b1 b0 P K f = oneF O 14 Q N L a1 a0 b1 b0 P K f := by krfl
def oneU15 (O Q16 Q17 Q18 Q19 Q20 Q21 Q22 Q23 Q24 Q25 N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : Nat :=
  unroll% [sp, fl, nz, nt, rst, lwb, dif, sF, srt, key3, kO, keyF, oneF, nthL, OfNat.ofNat, instOfNatNat] oneF O 15 (fun i => nthL [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, Q16, Q17, Q18, Q19, Q20, Q21, Q22, Q23, Q24, Q25] i) N L a1 a0 b1 b0 P K f
theorem oneU15_eq (Q : Nat → Nat) (O N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : oneU15 O (Q 16) (Q 17) (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25) N L a1 a0 b1 b0 P K f = oneF O 15 Q N L a1 a0 b1 b0 P K f := by krfl
def oneU16 (O Q17 Q18 Q19 Q20 Q21 Q22 Q23 Q24 Q25 N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : Nat :=
  unroll% [sp, fl, nz, nt, rst, lwb, dif, sF, srt, key3, kO, keyF, oneF, nthL, OfNat.ofNat, instOfNatNat] oneF O 16 (fun i => nthL [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, Q17, Q18, Q19, Q20, Q21, Q22, Q23, Q24, Q25] i) N L a1 a0 b1 b0 P K f
theorem oneU16_eq (Q : Nat → Nat) (O N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : oneU16 O (Q 17) (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25) N L a1 a0 b1 b0 P K f = oneF O 16 Q N L a1 a0 b1 b0 P K f := by krfl
def oneU17 (O Q18 Q19 Q20 Q21 Q22 Q23 Q24 Q25 N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : Nat :=
  unroll% [sp, fl, nz, nt, rst, lwb, dif, sF, srt, key3, kO, keyF, oneF, nthL, OfNat.ofNat, instOfNatNat] oneF O 17 (fun i => nthL [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, Q18, Q19, Q20, Q21, Q22, Q23, Q24, Q25] i) N L a1 a0 b1 b0 P K f
theorem oneU17_eq (Q : Nat → Nat) (O N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : oneU17 O (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25) N L a1 a0 b1 b0 P K f = oneF O 17 Q N L a1 a0 b1 b0 P K f := by krfl
def oneU18 (O Q19 Q20 Q21 Q22 Q23 Q24 Q25 N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : Nat :=
  unroll% [sp, fl, nz, nt, rst, lwb, dif, sF, srt, key3, kO, keyF, oneF, nthL, OfNat.ofNat, instOfNatNat] oneF O 18 (fun i => nthL [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, Q19, Q20, Q21, Q22, Q23, Q24, Q25] i) N L a1 a0 b1 b0 P K f
theorem oneU18_eq (Q : Nat → Nat) (O N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : oneU18 O (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25) N L a1 a0 b1 b0 P K f = oneF O 18 Q N L a1 a0 b1 b0 P K f := by krfl
def oneU19 (O Q20 Q21 Q22 Q23 Q24 Q25 N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : Nat :=
  unroll% [sp, fl, nz, nt, rst, lwb, dif, sF, srt, key3, kO, keyF, oneF, nthL, OfNat.ofNat, instOfNatNat] oneF O 19 (fun i => nthL [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, Q20, Q21, Q22, Q23, Q24, Q25] i) N L a1 a0 b1 b0 P K f
theorem oneU19_eq (Q : Nat → Nat) (O N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : oneU19 O (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25) N L a1 a0 b1 b0 P K f = oneF O 19 Q N L a1 a0 b1 b0 P K f := by krfl
def oneU20 (O Q21 Q22 Q23 Q24 Q25 N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : Nat :=
  unroll% [sp, fl, nz, nt, rst, lwb, dif, sF, srt, key3, kO, keyF, oneF, nthL, OfNat.ofNat, instOfNatNat] oneF O 20 (fun i => nthL [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, Q21, Q22, Q23, Q24, Q25] i) N L a1 a0 b1 b0 P K f
theorem oneU20_eq (Q : Nat → Nat) (O N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : oneU20 O (Q 21) (Q 22) (Q 23) (Q 24) (Q 25) N L a1 a0 b1 b0 P K f = oneF O 20 Q N L a1 a0 b1 b0 P K f := by krfl
def oneU21 (O Q22 Q23 Q24 Q25 N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : Nat :=
  unroll% [sp, fl, nz, nt, rst, lwb, dif, sF, srt, key3, kO, keyF, oneF, nthL, OfNat.ofNat, instOfNatNat] oneF O 21 (fun i => nthL [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, Q22, Q23, Q24, Q25] i) N L a1 a0 b1 b0 P K f
theorem oneU21_eq (Q : Nat → Nat) (O N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : oneU21 O (Q 22) (Q 23) (Q 24) (Q 25) N L a1 a0 b1 b0 P K f = oneF O 21 Q N L a1 a0 b1 b0 P K f := by krfl
def oneU22 (O Q23 Q24 Q25 N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : Nat :=
  unroll% [sp, fl, nz, nt, rst, lwb, dif, sF, srt, key3, kO, keyF, oneF, nthL, OfNat.ofNat, instOfNatNat] oneF O 22 (fun i => nthL [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, Q23, Q24, Q25] i) N L a1 a0 b1 b0 P K f
theorem oneU22_eq (Q : Nat → Nat) (O N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : oneU22 O (Q 23) (Q 24) (Q 25) N L a1 a0 b1 b0 P K f = oneF O 22 Q N L a1 a0 b1 b0 P K f := by krfl
def oneU23 (O Q24 Q25 N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : Nat :=
  unroll% [sp, fl, nz, nt, rst, lwb, dif, sF, srt, key3, kO, keyF, oneF, nthL, OfNat.ofNat, instOfNatNat] oneF O 23 (fun i => nthL [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, Q24, Q25] i) N L a1 a0 b1 b0 P K f
theorem oneU23_eq (Q : Nat → Nat) (O N L a1 a0 b1 b0 P K : Nat) (f : Nat → Nat → Nat → Nat) : oneU23 O (Q 24) (Q 25) N L a1 a0 b1 b0 P K f = oneF O 23 Q N L a1 a0 b1 b0 P K f := by krfl
def oneU (O x : Nat) : OneT := nthO [oneF O 0, fun Q => oneU1 O (Q 2) (Q 3) (Q 4) (Q 5) (Q 6) (Q 7) (Q 8) (Q 9) (Q 10) (Q 11) (Q 12) (Q 13) (Q 14) (Q 15) (Q 16) (Q 17) (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25), fun Q => oneU2 O (Q 3) (Q 4) (Q 5) (Q 6) (Q 7) (Q 8) (Q 9) (Q 10) (Q 11) (Q 12) (Q 13) (Q 14) (Q 15) (Q 16) (Q 17) (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25), fun Q => oneU3 O (Q 4) (Q 5) (Q 6) (Q 7) (Q 8) (Q 9) (Q 10) (Q 11) (Q 12) (Q 13) (Q 14) (Q 15) (Q 16) (Q 17) (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25), fun Q => oneU4 O (Q 5) (Q 6) (Q 7) (Q 8) (Q 9) (Q 10) (Q 11) (Q 12) (Q 13) (Q 14) (Q 15) (Q 16) (Q 17) (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25), fun Q => oneU5 O (Q 6) (Q 7) (Q 8) (Q 9) (Q 10) (Q 11) (Q 12) (Q 13) (Q 14) (Q 15) (Q 16) (Q 17) (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25), fun Q => oneU6 O (Q 7) (Q 8) (Q 9) (Q 10) (Q 11) (Q 12) (Q 13) (Q 14) (Q 15) (Q 16) (Q 17) (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25), fun Q => oneU7 O (Q 8) (Q 9) (Q 10) (Q 11) (Q 12) (Q 13) (Q 14) (Q 15) (Q 16) (Q 17) (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25), fun Q => oneU8 O (Q 9) (Q 10) (Q 11) (Q 12) (Q 13) (Q 14) (Q 15) (Q 16) (Q 17) (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25), fun Q => oneU9 O (Q 10) (Q 11) (Q 12) (Q 13) (Q 14) (Q 15) (Q 16) (Q 17) (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25), fun Q => oneU10 O (Q 11) (Q 12) (Q 13) (Q 14) (Q 15) (Q 16) (Q 17) (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25), fun Q => oneU11 O (Q 12) (Q 13) (Q 14) (Q 15) (Q 16) (Q 17) (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25), fun Q => oneU12 O (Q 13) (Q 14) (Q 15) (Q 16) (Q 17) (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25), fun Q => oneU13 O (Q 14) (Q 15) (Q 16) (Q 17) (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25), fun Q => oneU14 O (Q 15) (Q 16) (Q 17) (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25), fun Q => oneU15 O (Q 16) (Q 17) (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25), fun Q => oneU16 O (Q 17) (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25), fun Q => oneU17 O (Q 18) (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25), fun Q => oneU18 O (Q 19) (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25), fun Q => oneU19 O (Q 20) (Q 21) (Q 22) (Q 23) (Q 24) (Q 25), fun Q => oneU20 O (Q 21) (Q 22) (Q 23) (Q 24) (Q 25), fun Q => oneU21 O (Q 22) (Q 23) (Q 24) (Q 25), fun Q => oneU22 O (Q 23) (Q 24) (Q 25), fun Q => oneU23 O (Q 24) (Q 25)] x
theorem oneU_eq (O : Nat) : ∀ x, x < 24 → oneU O x = oneF O x
  | 0, _ => rfl
  | 1, _ => funext fun Q => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => oneU1_eq Q O _ _ _ _ _ _ _ _ _
  | 2, _ => funext fun Q => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => oneU2_eq Q O _ _ _ _ _ _ _ _ _
  | 3, _ => funext fun Q => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => oneU3_eq Q O _ _ _ _ _ _ _ _ _
  | 4, _ => funext fun Q => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => oneU4_eq Q O _ _ _ _ _ _ _ _ _
  | 5, _ => funext fun Q => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => oneU5_eq Q O _ _ _ _ _ _ _ _ _
  | 6, _ => funext fun Q => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => oneU6_eq Q O _ _ _ _ _ _ _ _ _
  | 7, _ => funext fun Q => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => oneU7_eq Q O _ _ _ _ _ _ _ _ _
  | 8, _ => funext fun Q => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => oneU8_eq Q O _ _ _ _ _ _ _ _ _
  | 9, _ => funext fun Q => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => oneU9_eq Q O _ _ _ _ _ _ _ _ _
  | 10, _ => funext fun Q => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => oneU10_eq Q O _ _ _ _ _ _ _ _ _
  | 11, _ => funext fun Q => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => oneU11_eq Q O _ _ _ _ _ _ _ _ _
  | 12, _ => funext fun Q => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => oneU12_eq Q O _ _ _ _ _ _ _ _ _
  | 13, _ => funext fun Q => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => oneU13_eq Q O _ _ _ _ _ _ _ _ _
  | 14, _ => funext fun Q => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => oneU14_eq Q O _ _ _ _ _ _ _ _ _
  | 15, _ => funext fun Q => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => oneU15_eq Q O _ _ _ _ _ _ _ _ _
  | 16, _ => funext fun Q => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => oneU16_eq Q O _ _ _ _ _ _ _ _ _
  | 17, _ => funext fun Q => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => oneU17_eq Q O _ _ _ _ _ _ _ _ _
  | 18, _ => funext fun Q => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => oneU18_eq Q O _ _ _ _ _ _ _ _ _
  | 19, _ => funext fun Q => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => oneU19_eq Q O _ _ _ _ _ _ _ _ _
  | 20, _ => funext fun Q => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => oneU20_eq Q O _ _ _ _ _ _ _ _ _
  | 21, _ => funext fun Q => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => oneU21_eq Q O _ _ _ _ _ _ _ _ _
  | 22, _ => funext fun Q => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => oneU22_eq Q O _ _ _ _ _ _ _ _ _
  | 23, _ => funext fun Q => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ => oneU23_eq Q O _ _ _ _ _ _ _ _ _
  | x + 24, h => absurd h (Nat.not_lt.2 (Nat.le_add_left 24 x))
/-- the look-up in the table stays a function -/
def lk0 (O k B : Nat) (C : Tab) (rq key : Nat) : Nat := (look O k B C rq key).1
def lookG (L : Nat → Nat → Nat) (O a b c d S : Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat) : Nat :=
  (fun rq => (fun r => (fun g => putQ O (dif a g) b fun a b => putQ O b c fun b c => putQ O c d fun c d => f a b c d (Nat.land (Nat.add S (Nat.land g (valQ O r))) (Nat.mul 2147483647 O)))
    (dif rq (nz O (Nat.land (Nat.xor r a) (Nat.mul 65535 O))))) (L rq a)) (nz O a)
theorem lookG_eq (O k B : Nat) (C : Tab) (a b c d S : Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat) : lookG (lk0 O k B C) O a b c d S f = lookQ O k B C a b c d S f := rfl
def lookV (O k B : Nat) (C : Tab) (a b c d S : Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat) : Nat := unroll% [sp, fl, nz, nt, dif, putQ, valQ, lookG, OfNat.ofNat, instOfNatNat] lookG (lk0 O k B C) O a b c d S f
theorem lookV_eq (O k B : Nat) (C : Tab) (a b c d S : Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat) : lookV O k B C a b c d S f = lookG (lk0 O k B C) O a b c d S f := by krfl
/-- **the test of finished hulls**, as the kernel computes it -/
def finV (k m : Nat) (T : FTab) (F : FF) : Nat := finT (oneU (ones k)) (lookV (ones k) k (Nat.shiftLeft 32 k) T.C) (ones k) m T F.q F.l1 F.l0 F.u
end T25.Lane.Hl
