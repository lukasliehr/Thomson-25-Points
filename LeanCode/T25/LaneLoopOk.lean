import T25.LaneLoop
import T25.LaneE5
/-! The loop over iterations, pools and widths keeps live states: a complete run without errors shows that there was none. Any property `J` of a lane, any test of finished lanes. -/
namespace T25.Lane
variable {J : PL → Prop} {K : FF → Prop} {k l : ℕ}

/-! ## flat pools -/
theorem nthL_map (f : Nat → Nat) (h0 : f 0 = 0) (l : List Nat) (i : Nat) : f (nthL l i) = nthL (l.map f) i := by
  induction l generalizing i with
  | nil => exact h0
  | cons a l ih => cases i with
    | zero => rfl
    | succ i => exact ih i
theorem fl_q (s : PL) (i : Nat) : s.fl.pl.q i = s.q i ∨ s.fl.pl.q i = 0 :=
  match i with
  | 0 => .inr rfl
  | 1 => .inl rfl
  | 2 => .inl rfl
  | 3 => .inl rfl
  | 4 => .inl rfl
  | 5 => .inl rfl
  | 6 => .inl rfl
  | 7 => .inl rfl
  | 8 => .inl rfl
  | 9 => .inl rfl
  | 10 => .inl rfl
  | 11 => .inl rfl
  | 12 => .inl rfl
  | 13 => .inl rfl
  | 14 => .inl rfl
  | 15 => .inl rfl
  | 16 => .inl rfl
  | 17 => .inl rfl
  | 18 => .inl rfl
  | 19 => .inl rfl
  | 20 => .inl rfl
  | 21 => .inl rfl
  | 22 => .inl rfl
  | 23 => .inl rfl
  | 24 => .inl rfl
  | 25 => .inl rfl
  | _ + 26 => .inr rfl
theorem fl_t (s : PL) (i : Nat) : s.fl.pl.t i = s.t i ∨ s.fl.pl.t i = 0 :=
  match i with
  | 0 => .inr rfl
  | 1 => .inl rfl
  | 2 => .inl rfl
  | 3 => .inl rfl
  | 4 => .inl rfl
  | 5 => .inl rfl
  | 6 => .inl rfl
  | 7 => .inl rfl
  | 8 => .inl rfl
  | 9 => .inl rfl
  | 10 => .inl rfl
  | 11 => .inl rfl
  | 12 => .inl rfl
  | 13 => .inl rfl
  | 14 => .inl rfl
  | 15 => .inl rfl
  | 16 => .inl rfl
  | 17 => .inl rfl
  | 18 => .inl rfl
  | 19 => .inl rfl
  | 20 => .inl rfl
  | 21 => .inl rfl
  | 22 => .inl rfl
  | 23 => .inl rfl
  | 24 => .inl rfl
  | 25 => .inl rfl
  | _ + 26 => .inr rfl
theorem gl_q (s : FF) (i : Nat) : s.gl.ff.q i = s.q i ∨ s.gl.ff.q i = 0 :=
  match i with
  | 0 => .inr rfl
  | 1 => .inl rfl
  | 2 => .inl rfl
  | 3 => .inl rfl
  | 4 => .inl rfl
  | 5 => .inl rfl
  | 6 => .inl rfl
  | 7 => .inl rfl
  | 8 => .inl rfl
  | 9 => .inl rfl
  | 10 => .inl rfl
  | 11 => .inl rfl
  | 12 => .inl rfl
  | 13 => .inl rfl
  | 14 => .inl rfl
  | 15 => .inl rfl
  | 16 => .inl rfl
  | 17 => .inl rfl
  | 18 => .inl rfl
  | 19 => .inl rfl
  | 20 => .inl rfl
  | 21 => .inl rfl
  | 22 => .inl rfl
  | 23 => .inl rfl
  | 24 => .inl rfl
  | 25 => .inl rfl
  | _ + 26 => .inr rfl
theorem fl_get (s : PL) (i : Ix) : s.fl.pl.get i = s.get i ∨ s.fl.pl.get i = 0 := by
  cases i with
  | q i => exact fl_q s i
  | t i => exact fl_t s i
  | _ => exact .inl rfl
theorem gl_get (s : FF) (i : IxF) : s.gl.ff.get i = s.get i ∨ s.gl.ff.get i = 0 := by
  cases i with
  | q i => exact gl_q s i
  | _ => exact .inl rfl
theorem Wf.fl {s : PL} (h : Wf k s) : Wf k s.fl.pl := by
  refine wf_of (fun i => ?_) (fun i => ?_) (fun i => ?_) <;> rcases fl_get s i with e | e <;> rw [e]
  · exact h.ok' i
  · exact ok_zero k
  · exact h.lo' i
  · exact lo_zero
  · exact h.dz i
  · exact dz_zero _
theorem WfF.gl {s : FF} (h : WfF k s) : WfF k s.gl.ff := by
  refine wfF_of (fun i => ?_) (fun i => ?_) (fun i => ?_) <;> rcases gl_get s i with e | e <;> rw [e]
  · exact h.ok' i
  · exact ok_zero k
  · exact h.lo' i
  · exact lo_zero
  · exact h.dz i
  · exact dz_zero _
/-- the rows and columns 0 and from 26 on do not count -/
def Loc (J : PL → Prop) : Prop := ∀ w, J w → J w.fl.pl
def LocF (K : FF → Prop) : Prop := ∀ w, K w → K w.gl.ff
theorem vw_fl_q (s : PL) (l i : ℕ) : (vw s.fl.pl l).q i = (vw s l).fl.pl.q i :=
  match i with
  | 0 => ln_zero l
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | 10 => rfl
  | 11 => rfl
  | 12 => rfl
  | 13 => rfl
  | 14 => rfl
  | 15 => rfl
  | 16 => rfl
  | 17 => rfl
  | 18 => rfl
  | 19 => rfl
  | 20 => rfl
  | 21 => rfl
  | 22 => rfl
  | 23 => rfl
  | 24 => rfl
  | 25 => rfl
  | _ + 26 => ln_zero l
theorem vw_fl_t (s : PL) (l i : ℕ) : (vw s.fl.pl l).t i = (vw s l).fl.pl.t i :=
  match i with
  | 0 => ln_zero l
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | 10 => rfl
  | 11 => rfl
  | 12 => rfl
  | 13 => rfl
  | 14 => rfl
  | 15 => rfl
  | 16 => rfl
  | 17 => rfl
  | 18 => rfl
  | 19 => rfl
  | 20 => rfl
  | 21 => rfl
  | 22 => rfl
  | 23 => rfl
  | 24 => rfl
  | 25 => rfl
  | _ + 26 => ln_zero l
theorem vf_gl_q (s : FF) (l i : ℕ) : (vf s.gl.ff l).q i = (vf s l).gl.ff.q i :=
  match i with
  | 0 => ln_zero l
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | 10 => rfl
  | 11 => rfl
  | 12 => rfl
  | 13 => rfl
  | 14 => rfl
  | 15 => rfl
  | 16 => rfl
  | 17 => rfl
  | 18 => rfl
  | 19 => rfl
  | 20 => rfl
  | 21 => rfl
  | 22 => rfl
  | 23 => rfl
  | 24 => rfl
  | 25 => rfl
  | _ + 26 => ln_zero l
theorem vw_fl (s : PL) (l : ℕ) : vw s.fl.pl l = (vw s l).fl.pl := get_ext fun i => by
  cases i with
  | q i => exact vw_fl_q s l i
  | t i => exact vw_fl_t s l i
  | _ => rfl
theorem vf_gl (s : FF) (l : ℕ) : vf s.gl.ff l = (vf s l).gl.ff := getF_ext fun i => by
  cases i with
  | q i => exact vf_gl_q s l i
  | _ => rfl
theorem Has.fl (hJ : Loc J) {s : PL} (H : Has J s l) : Has J s.fl.pl l := by
  obtain ⟨hu, ⟨hx, hj⟩ | ⟨c, hc, hj⟩⟩ := H
  · exact ⟨hu, .inl ⟨hx, by rw [vw_fl]; exact hJ _ hj⟩⟩
  · exact ⟨hu, .inr ⟨c, hc, by rw [vw_fl]; exact hJ _ hj⟩⟩
theorem Ex.fl (hJ : Loc J) {s : PL} (H : Ex J s) : Ex J s.fl.pl := let ⟨l, h⟩ := H; ⟨l, h.fl hJ⟩
theorem ExF.gl (hK : LocF K) {s : FF} (H : ExF K s) : ExF K s.gl.ff := let ⟨l, h1, h2⟩ := H; ⟨l, h1, by rw [vf_gl]; exact hK _ h2⟩
theorem WfF.wide {s : FF} {j : ℕ} (h : WfF k s) (hj : k ≤ j) : WfF j s := wfF_of (fun i => ok_mono (h.ok' i) hj) h.lo' h.dz
theorem wf_zero (k : ℕ) : Wf k FL.zero.pl := by
  refine (wf_of (s := ⟨fun _ => 0, fun _ => 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (fun i => ?_) (fun i => ?_) (fun i => ?_)).fl <;> cases i <;> first | exact ok_zero k | exact lo_zero | exact dz_zero _
theorem wfF_zero' (k : ℕ) : WfF k GL.zero.ff := (wfF_zero k).gl
theorem no_ex_zero : ¬Ex J FL.zero.pl := no_ex rfl
theorem no_exF_zero : ¬ExF K GL.zero.ff := no_exF rfl

/-! ## the state of the loop -/
theorem frc_eq {α : Type} (n : Nat) (f : Nat → α) : frc n f = f n := by cases n <;> rfl
theorem ite_t {α : Type} {b : Bool} (h : b = true) (t e : α) : ite' b t e = t := by subst h; rfl
theorem ite_f {α : Type} {b : Bool} (h : ¬b = true) (t e : α) : ite' b t e = e := by rw [Bool.not_eq_true] at h; subst h; rfl
def LpAll (p : FL → Prop) : Lp → Prop
  | .nil => True
  | .cons z r => p z ∧ LpAll p r
def LpEx (p : FL → Prop) : Lp → Prop
  | .nil => False
  | .cons z r => p z ∨ LpEx p r
theorem LpAll.imp {p q : FL → Prop} (h : ∀ z, p z → q z) : ∀ {L}, LpAll p L → LpAll q L
  | .nil, _ => trivial
  | .cons _ _, ⟨a, b⟩ => ⟨h _ a, b.imp h⟩
structure St (k : ℕ) (P Z A : FL) (F : GL) (L : Lp) : Prop where
  P : Wf k P.pl
  Z : Wf k Z.pl
  A : Wf k A.pl
  F : WfF k F.ff
  L : LpAll (fun z => Wf k z.pl) L
/-- some state is live, or a finished one is really there -/
def Lv (J : PL → Prop) (K : FF → Prop) (P Z A : FL) (F : GL) (L : Lp) : Prop := Ex J P.pl ∨ Ex J Z.pl ∨ Ex J A.pl ∨ ExF K F.ff ∨ LpEx (fun z => Ex J z.pl) L
/-- one iteration -/
structure StepOk (J : PL → Prop) (K : FF → Prop) (I : Nat → Nat → Nat → FL → FL → FL → GL → Io) (kn km : ℕ) : Prop where
  wf : ∀ {k} it {P Z A F}, kn ≤ k → k ≤ km → Wf k P.pl → Wf k Z.pl → Wf k A.pl → WfF k F.ff →
    Wf k (I k (ones k) it P Z A F).P.pl ∧ Wf k (I k (ones k) it P Z A F).Z.pl ∧ Wf k (I k (ones k) it P Z A F).A.pl ∧ WfF k (I k (ones k) it P Z A F).F.ff
  ok : ∀ {k} it {P Z A F}, kn ≤ k → k ≤ km → Wf k P.pl → Wf k Z.pl → Wf k A.pl → WfF k F.ff → (I k (ones k) it P Z A F).er = 0 →
    (Ex J P.pl ∨ Ex J Z.pl ∨ Ex J A.pl ∨ ExF K F.ff) →
    Ex J (I k (ones k) it P Z A F).P.pl ∨ Ex J (I k (ones k) it P Z A F).Z.pl ∨ Ex J (I k (ones k) it P Z A F).A.pl ∨ ExF K (I k (ones k) it P Z A F).F.ff
/-- the test of the finished lanes -/
def TestOk (K : FF → Prop) (E : Nat → GL → Nat) (kn km : ℕ) : Prop := ∀ k F, kn ≤ k → k ≤ km → WfF k F.ff → E k F = 0 → ¬ExF K F.ff
theorem good_iff {r : Rt} : r.good = true ↔ r.ok = 1 ∧ r.fi = 0 ∧ r.er = 0 := by
  unfold Rt.good; rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq]
/-- if all runs `j` from a state are good, then nothing is live in the state -/
def Fd (J : PL → Prop) (K : FF → Prop) (kn km : ℕ) {ι : Type} (T : ι → Tl) : Prop := ∀ k P Z A F L oP oZ oA oF it nd fi er, kn ≤ k → k ≤ km → St k P Z A F L →
  (∀ j, (T j k P Z A F L oP oZ oA oF it nd fi er).good = true) → fi = 0 ∧ er = 0 ∧ ¬Lv J K P Z A F L

section loop
variable (I : Nat → Nat → Nat → FL → FL → FL → GL → Io) (E : Nat → GL → Nat) (C : Pol)
noncomputable def runL (ih : Tl) (it nd er k : Nat) (P : FL) (F : GL) (fi : Nat) (Z A : FL) (L : Lp) : Rt :=
  (fun r => frc (Nat.succ it) fun it => frc (Nat.add nd r.nd) fun nd => frc (Nat.lor er r.er) fun er => frc r.oP fun oP => frc r.oZ fun oZ => frc r.oA fun oA => frc r.oF fun oF =>
    ite' (or (Nat.ble (Nat.mul C.hf (Nat.shiftLeft 1 k)) (Nat.mul 16 oF)) (Nat.beq r.nd 0)) (frc (Nat.add fi (E k r.F)) fun fi => ih k r.P r.Z r.A GL.zero L oP oZ oA 0 it nd fi er)
      (ih k r.P r.Z r.A r.F L oP oZ oA oF it nd fi er)) (I k (ones k) it P Z A F)
noncomputable def goL (ih : Tl) (L : Lp) (oP oZ oA it nd er k : Nat) (P Z A : FL) (F : GL) (fi : Nat) : Rt :=
  (fun run => ite' (Nat.ble (Nat.succ (Nat.mul C.ha (Nat.shiftLeft 1 k))) (Nat.mul 16 oA))
    (ite' (Nat.ble (Nat.mul C.ls (Nat.shiftLeft 1 k)) (Nat.mul 16 oZ)) (run Z FL.zero (Lp.cons A L)) (run A Z L))
    (ite' (Nat.ble (Nat.mul C.ls (Nat.shiftLeft 1 k)) (Nat.mul 16 oZ)) (run Z A L)
      (Lp.rec (motive := fun _ => Rt) (ite' (Nat.ble oA oZ) (run Z A L) (run A Z L))
        (fun z r _ => (fun m => (fun Z A => ite' (Nat.beq Z.u 0) (run z A r) (run Z A L)) m.1.fl m.2.fl) (merge (ones k) Z.pl A.pl)) L))) (runL I E C ih it nd er k P F fi)
theorem loop_succ (T : Tl) (f k : Nat) (P Z A : FL) (F : GL) (L : Lp) (oP oZ oA oF it nd fi er : Nat) : loop I E C T (f + 1) k P Z A F L oP oZ oA oF it nd fi er =
    ite' (Nat.beq (Nat.lor P.u (Nat.lor Z.u A.u)) 0)
      (Lp.rec (motive := fun _ => Rt) ⟨it, nd, Nat.add fi (E k F), er, 1⟩ (fun z r _ => loop I E C T f k P z A F r 0 (cnt (ones k) z.u) 0 oF it nd fi er) L)
      (ite' (and (Nat.ble (Nat.succ k) C.km) (Nat.ble (Nat.mul C.ww (Nat.shiftLeft 1 k)) (Nat.mul 16 (Nat.add oP (Nat.add oZ oA)))))
        (frc (Nat.succ k) fun k => goL I E C (loop I E C T f) L oP oZ oA it nd er k P Z A F fi)
        (ite' (and (and (Nat.ble (Nat.succ C.kn) k) (Lp.rec (motive := fun _ => Bool) true (fun _ _ _ => false) L)) (Nat.ble (Nat.mul 16 (Nat.add oP (Nat.add oZ oA))) (Nat.mul C.fw (Nat.shiftLeft 1 k))))
          (ite' (Nat.beq (Nat.lor (hi k (P.fold k)) (Nat.lor (hi k (Z.fold k)) (hi k (A.fold k)))) 0)
            (frc (Nat.pred k) fun k' => frc (Nat.add fi (E (Nat.succ k') F)) fun fi => goL I E C (loop I E C T f) L oP oZ oA it nd er k' (P.fold k) (Z.fold k) (A.fold k) GL.zero fi)
            (goL I E C (loop I E C T f) L oP oZ oA it nd er k (P.fold k) (Z.fold k) (A.fold k) F fi))
          (goL I E C (loop I E C T f) L oP oZ oA it nd er k P Z A F fi))) := by
  rfl
variable {I E C} {ι : Type} [Nonempty ι]
omit [Nonempty ι] in
theorem all_ite {b : Bool} {t e : ι → Rt} (h : ∀ j, (ite' b (t j) (e j)).good = true) : (b = true ∧ ∀ j, (t j).good = true) ∨ ((¬b = true) ∧ ∀ j, (e j).good = true) := by
  cases b
  · exact .inr ⟨by decide, h⟩
  · exact .inl ⟨rfl, h⟩
omit [Nonempty ι] in
theorem run_fd (S : StepOk J K I C.kn C.km) (hE : TestOk K E C.kn C.km) {ih : ι → Tl} (H : Fd J K C.kn C.km ih) {it nd er k : ℕ} {P Z A : FL} {F : GL} {L : Lp} {fi : ℕ}
    (h1 : C.kn ≤ k) (h2 : k ≤ C.km) (s : St k P Z A F L) (h : ∀ j, (runL I E C (ih j) it nd er k P F fi Z A L).good = true) : fi = 0 ∧ er = 0 ∧ ¬Lv J K P Z A F L := by
  unfold runL at h
  simp only [frc_eq] at h
  obtain ⟨w1, w2, w3, w4⟩ := S.wf it h1 h2 s.P s.Z s.A s.F
  have fin : ∀ {F'}, (ExF K (I k (ones k) it P Z A F).F.ff → ExF K F'.ff) → Nat.lor er (I k (ones k) it P Z A F).er = 0 → ¬Lv J K (I k (ones k) it P Z A F).P (I k (ones k) it P Z A F).Z (I k (ones k) it P Z A F).A F' L →
      er = 0 ∧ ¬Lv J K P Z A F L := fun {F'} hF e n => by
    obtain ⟨e1, e2⟩ := or_nz e
    refine ⟨e1, fun v => n ?_⟩
    have o := S.ok (J := J) (K := K) it h1 h2 s.P s.Z s.A s.F e2
    rcases v with v | v | v | v | v
    · rcases o (.inl v) with o | o | o | o; exact .inl o; exact .inr (.inl o); exact .inr (.inr (.inl o)); exact .inr (.inr (.inr (.inl (hF o))))
    · rcases o (.inr (.inl v)) with o | o | o | o; exact .inl o; exact .inr (.inl o); exact .inr (.inr (.inl o)); exact .inr (.inr (.inr (.inl (hF o))))
    · rcases o (.inr (.inr (.inl v))) with o | o | o | o; exact .inl o; exact .inr (.inl o); exact .inr (.inr (.inl o)); exact .inr (.inr (.inr (.inl (hF o))))
    · rcases o (.inr (.inr (.inr v))) with o | o | o | o; exact .inl o; exact .inr (.inl o); exact .inr (.inr (.inl o)); exact .inr (.inr (.inr (.inl (hF o))))
    · exact .inr (.inr (.inr (.inr v)))
  rcases all_ite h with ⟨-, h⟩ | ⟨-, h⟩
  · obtain ⟨f0, e0, n⟩ := H _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 ⟨w1, w2, w3, wfF_zero' k, s.L⟩ h
    have f0 : fi + E k (I k (ones k) it P Z A F).F = 0 := f0
    exact ⟨by omega, fin (F' := GL.zero) (fun v => absurd v (hE _ _ h1 h2 w4 (by omega))) e0 n⟩
  · obtain ⟨f0, e0, n⟩ := H _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 ⟨w1, w2, w3, w4, s.L⟩ h
    exact ⟨f0, fin (fun v => v) e0 n⟩
theorem go_fd (hJ : Loc J) (S : StepOk J K I C.kn C.km) (hE : TestOk K E C.kn C.km) {ih : ι → Tl} (H : Fd J K C.kn C.km ih) {oP oZ oA it nd er k : ℕ} {P Z A : FL} {F : GL} {L : Lp} {fi : ℕ}
    (h1 : C.kn ≤ k) (h2 : k ≤ C.km) (s : St k P Z A F L) (h : ∀ j, (goL I E C (ih j) L oP oZ oA it nd er k P Z A F fi).good = true) : fi = 0 ∧ er = 0 ∧ ¬Lv J K P Z A F L := by
  unfold goL at h
  have ZA : (∀ j, (runL I E C (ih j) it nd er k P F fi Z A L).good = true) → fi = 0 ∧ er = 0 ∧ ¬Lv J K P Z A F L := run_fd S hE H h1 h2 s
  have AZ : (∀ j, (runL I E C (ih j) it nd er k P F fi A Z L).good = true) → fi = 0 ∧ er = 0 ∧ ¬Lv J K P Z A F L := fun h => by
    obtain ⟨a, b, n⟩ := run_fd S hE H h1 h2 ⟨s.P, s.A, s.Z, s.F, s.L⟩ h
    refine ⟨a, b, fun v => n ?_⟩
    rcases v with v | v | v | v
    exacts [.inl v, .inr (.inr (.inl v)), .inr (.inl v), .inr (.inr (.inr v))]
  rcases all_ite h with ⟨-, h⟩ | ⟨-, h⟩
  · rcases all_ite h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨a, b, n⟩ := run_fd (L := .cons A L) S hE H h1 h2 ⟨s.P, s.Z, wf_zero k, s.F, s.A, s.L⟩ h
      refine ⟨a, b, fun v => n ?_⟩
      rcases v with v | v | v | v | v
      exacts [.inl v, .inr (.inl v), .inr (.inr (.inr (.inr (.inl v)))), .inr (.inr (.inr (.inl v))), .inr (.inr (.inr (.inr (.inr v))))]
    · exact AZ h
  rcases all_ite h with ⟨-, h⟩ | ⟨-, h⟩
  · exact ZA h
  cases L with
  | nil =>
    rcases all_ite h with ⟨-, h⟩ | ⟨-, h⟩
    · exact ZA h
    · exact AZ h
  | cons z r =>
    obtain ⟨m1, m2⟩ := merge_wf s.Z s.A
    have mo : Ex J Z.pl ∨ Ex J A.pl → Ex J (merge (ones k) Z.pl A.pl).1.fl.pl ∨ Ex J (merge (ones k) Z.pl A.pl).2.fl.pl := fun v => (merge_ok s.Z s.A v).imp (Ex.fl hJ) (Ex.fl hJ)
    rcases all_ite h with ⟨c, h⟩ | ⟨-, h⟩
    · obtain ⟨a, b, n⟩ := run_fd S hE H h1 h2 ⟨s.P, s.L.1, m2.fl, s.F, s.L.2⟩ h
      have mo : Ex J Z.pl ∨ Ex J A.pl → Ex J (merge (ones k) Z.pl A.pl).2.fl.pl := fun v => (mo v).resolve_left (no_ex (Nat.eq_of_beq_eq_true c))
      refine ⟨a, b, fun v => n ?_⟩
      rcases v with v | v | v | v | v | v
      exacts [.inl v, .inr (.inr (.inl (mo (.inl v)))), .inr (.inr (.inl (mo (.inr v)))), .inr (.inr (.inr (.inl v))), .inr (.inl v), .inr (.inr (.inr (.inr v)))]
    · obtain ⟨a, b, n⟩ := run_fd S hE H h1 h2 ⟨s.P, m1.fl, m2.fl, s.F, s.L⟩ h
      have mo : Ex J Z.pl ∨ Ex J A.pl → Lv J K P (merge (ones k) Z.pl A.pl).1.fl (merge (ones k) Z.pl A.pl).2.fl F (.cons z r) := fun v => (mo v).elim (fun v => .inr (.inl v)) fun v => .inr (.inr (.inl v))
      refine ⟨a, b, fun v => n ?_⟩
      rcases v with v | v | v | v
      exacts [.inl v, mo (.inl v), mo (.inr v), .inr (.inr (.inr v))]
theorem sh16 (j : ℕ) : Nat.shiftLeft 16 (j + 1) = 32 * 2 ^ j := by rw [shl_def, Nat.shiftLeft_eq, Nat.pow_succ]; omega
theorem foldL_wf {j : ℕ} {s : FL} (h : Wf (j + 1) s.pl) : Wf (j + 1) (s.fold (j + 1)).pl := by
  unfold FL.fold; rw [sh16]; exact (fold_wf (Nat.lt_succ_self j) (Nat.le_refl _) h).fl
theorem foldL_ok (hJ : Loc J) {j : ℕ} {s : FL} (h : Wf (j + 1) s.pl) (v : Ex J s.pl) : Ex J (s.fold (j + 1)).pl := by
  unfold FL.fold; rw [sh16]; exact (fold_ok (Nat.lt_succ_self j) (Nat.le_refl _) h v).fl hJ
theorem half_wf {j : ℕ} {s : FL} (h : Wf (j + 1) s.pl) (h0 : hi (j + 1) s = 0) : Wf j s.pl := by
  refine h.half ?_
  unfold hi at h0; rw [sh16] at h0
  rw [show Nat.shiftLeft 32 j = 32 * 2 ^ j from Nat.shiftLeft_eq 32 j]; exact h0
theorem loop_fd (hJ : Loc J) (S : StepOk J K I C.kn C.km) (hE : TestOk K E C.kn C.km) {T : ι → Tl} (hT : Fd J K C.kn C.km T) (f : ℕ) : Fd J K C.kn C.km fun j => loop I E C (T j) f := by
  induction f with
  | zero => exact hT
  | succ f H =>
    intro k P Z A F L oP oZ oA oF it nd fi er h1 h2 s h
    simp only [loop_succ, frc_eq] at h
    have G := fun {oP oZ oA it nd er k : ℕ} {P Z A : FL} {F : GL} {L : Lp} {fi : ℕ} => go_fd (oP := oP) (oZ := oZ) (oA := oA) (it := it) (nd := nd) (er := er) (k := k) (P := P) (Z := Z) (A := A) (F := F) (L := L) (fi := fi) hJ S hE H
    rcases all_ite h with ⟨c, h⟩ | ⟨-, h⟩
    · obtain ⟨u1, u2⟩ := or_nz (Nat.eq_of_beq_eq_true c)
      obtain ⟨u2, u3⟩ := or_nz u2
      have n1 : ¬Ex J P.pl := no_ex u1
      have n2 : ¬Ex J Z.pl := no_ex u2
      have n3 : ¬Ex J A.pl := no_ex u3
      cases L with
      | nil =>
        obtain ⟨-, f0, e0⟩ := good_iff.1 (h (Classical.arbitrary ι))
        have f0 : fi + E k F = 0 := f0
        refine ⟨by omega, e0, ?_⟩
        rintro (v | v | v | v | v)
        exacts [n1 v, n2 v, n3 v, hE _ _ h1 h2 s.F (by omega) v, v]
      | cons z r =>
        obtain ⟨a, b, n⟩ := H _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 ⟨s.P, s.L.1, s.A, s.F, s.L.2⟩ h
        refine ⟨a, b, fun v => n ?_⟩
        rcases v with v | v | v | v | v | v
        exacts [.inl v, absurd v n2, .inr (.inr (.inl v)), .inr (.inr (.inr (.inl v))), .inr (.inl v), .inr (.inr (.inr (.inr v)))]
    rcases all_ite h with ⟨c, h⟩ | ⟨-, h⟩
    · rw [Bool.and_eq_true] at c
      have c := Nat.le_of_ble_eq_true c.1
      exact G (h1.trans (Nat.le_succ k)) c ⟨s.P.wide (Nat.le_succ k), s.Z.wide (Nat.le_succ k), s.A.wide (Nat.le_succ k), s.F.wide (Nat.le_succ k), s.L.imp fun z w => w.wide (Nat.le_succ k)⟩ h
    rcases all_ite h with ⟨c, h⟩ | ⟨-, h⟩
    · rw [Bool.and_eq_true, Bool.and_eq_true] at c
      have c1 := Nat.le_of_ble_eq_true c.1.1
      cases L with
      | cons z r => cases c.1.2
      | nil =>
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have w1 := foldL_wf s.P; have w2 := foldL_wf s.Z; have w3 := foldL_wf s.A
        have o1 := foldL_ok hJ s.P; have o2 := foldL_ok hJ s.Z; have o3 := foldL_ok hJ s.A
        rcases all_ite h with ⟨c, h⟩ | ⟨-, h⟩
        · obtain ⟨u1, u2⟩ := or_nz (Nat.eq_of_beq_eq_true c)
          obtain ⟨u2, u3⟩ := or_nz u2
          obtain ⟨f0, e0, n⟩ := G (L := .nil) (show C.kn ≤ j by omega) (by omega) ⟨half_wf w1 u1, half_wf w2 u2, half_wf w3 u3, wfF_zero' j, trivial⟩ h
          have f0 : fi + E (j + 1) F = 0 := f0
          refine ⟨by omega, e0, fun v => ?_⟩
          rcases v with v | v | v | v | v
          exacts [n (.inl (o1 v)), n (.inr (.inl (o2 v))), n (.inr (.inr (.inl (o3 v)))), hE _ _ h1 h2 s.F (by omega) v, v]
        · obtain ⟨f0, e0, n⟩ := G (L := .nil) h1 h2 ⟨w1, w2, w3, s.F, trivial⟩ h
          refine ⟨f0, e0, fun v => n ?_⟩
          rcases v with v | v | v | v
          exacts [.inl (o1 v), .inr (.inl (o2 v)), .inr (.inr (.inl (o3 v))), .inr (.inr (.inr v))]
    · exact G h1 h2 s h
theorem stop_fd : Fd J K C.kn C.km fun _ : ι => stop := fun k P Z A F L oP oZ oA oF it nd fi er _ _ _ h => by
  cases (good_iff.1 (h (Classical.arbitrary ι))).1
end loop

/-! ## units -/
/-- a bit in every lane whose number is a multiple of `2 ^ m` -/
theorem ln_str (m n l : ℕ) : ln (Nat.rec 1 (fun i o => Nat.lor o (Nat.shiftLeft o (Nat.shiftLeft 32 (Nat.add m i)))) n : ℕ) l = if l < 2 ^ (m + n) ∧ l % 2 ^ m = 0 then 1 else 0 := by
  induction n generalizing l with
  | zero =>
    show ln 1 l = _
    have p := Nat.two_pow_pos m
    cases l with
    | zero => rw [if_pos ⟨p, Nat.zero_mod _⟩]; rfl
    | succ l =>
      rw [if_neg]
      · exact ln_of_ok (k := 0) (show 1 < 2 ^ (32 * 2 ^ 0) by decide) (by omega)
      · rintro ⟨h1, h2⟩; rw [Nat.mod_eq_of_lt (show l + 1 < 2 ^ m from h1)] at h2; omega
  | succ n ih =>
    have p := Nat.two_pow_pos (m + n)
    have e : Nat.shiftLeft 32 (Nat.add m n) = 32 * 2 ^ (m + n) := Nat.shiftLeft_eq 32 _
    show ln (Nat.lor _ (Nat.shiftLeft _ (Nat.shiftLeft 32 (Nat.add m n)))) l = _
    rw [e, ln_lor, ln_up, ih, ih, ← Nat.add_assoc, Nat.pow_succ]
    have md : 2 ^ (m + n) ≤ l → (l - 2 ^ (m + n)) % 2 ^ m = l % 2 ^ m := fun h => by
      rw [Nat.pow_add]; rw [Nat.pow_add] at h; exact Nat.sub_mul_mod h
    by_cases h1 : l < 2 ^ (m + n)
    · rw [if_neg (show ¬2 ^ (m + n) ≤ l by omega), or_z]
      by_cases h2 : l % 2 ^ m = 0
      · rw [if_pos ⟨h1, h2⟩, if_pos ⟨by omega, h2⟩]
      · rw [if_neg fun q => h2 q.2, if_neg fun q => h2 q.2]
    · rw [if_neg fun q => h1 q.1, if_pos (show 2 ^ (m + n) ≤ l by omega), md (by omega), z_or]
      by_cases h2 : l % 2 ^ m = 0
      · by_cases h3 : l < 2 ^ (m + n) * 2
        · rw [if_pos ⟨by omega, h2⟩, if_pos ⟨h3, h2⟩]
        · rw [if_neg fun q => h3 (by omega), if_neg fun q => h3 q.1]
      · rw [if_neg fun q => h2 q.2, if_neg fun q => h2 q.2]
theorem ln_mask' (m j n l : ℕ) : ln (mask m j n) l = if j ≤ l ∧ l - j < 2 ^ (m + n) ∧ (l - j) % 2 ^ m = 0 then 2 ^ 32 - 1 else 0 := by
  unfold mask
  rw [show Nat.mul 32 j = 32 * j from rfl, ln_up]
  split
  · rename_i h
    rw [ln_mask (fun l => by rw [ln_str]; split <;> omega), ln_str]
    by_cases c : l - j < 2 ^ (m + n) ∧ (l - j) % 2 ^ m = 0
    · rw [if_pos (show j ≤ l ∧ _ from ⟨h, c⟩), if_neg]; rw [if_pos c]; decide
    · rw [if_neg (show ¬(j ≤ l ∧ _) from fun q => c q.2), if_pos]; exact if_neg c
  · rename_i h; rw [if_neg fun q => h q.1]
theorem mk_mask' (m j n : ℕ) : Mk (mask m j n) := fun l => by rw [ln_mask']; split; exact .inr rfl; exact .inl rfl
/-- lane `l` is in the unit `l % 2 ^ m` -/
theorem mask_mem {m k l : ℕ} (hm : m ≤ k) (hl : l < 2 ^ k) : ln (mask m (l % 2 ^ m) (Nat.sub k m)) l ≠ 0 := by
  rw [ln_mask', if_pos]
  · decide
  · refine ⟨Nat.mod_le _ _, ?_, ?_⟩
    · rw [show m + Nat.sub k m = k from Nat.add_sub_of_le hm]; omega
    · exact Nat.sub_mod_eq_zero_of_mod_eq (Nat.mod_mod _ _).symm
theorem keepL_wf {M : ℕ} (hM : Mk M) {s : FL} (h : Wf k s.pl) : Wf k (s.keep M).pl := (keep_wf hM h).fl
theorem keepL_ok (hJ : Loc J) {m : ℕ} (hm : m ≤ k) {s : FL} (h : Wf k s.pl) (v : Ex J s.pl) : ∃ j : Fin (2 ^ m), Ex J (s.keep (mask m j (Nat.sub k m))).pl := by
  obtain ⟨j, hj⟩ := keep_ok (k := k) (M := fun j : Fin (2 ^ m) => mask m j (Nat.sub k m)) (fun j => mk_mask' _ _ _) (fun l hl => ⟨⟨l % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩, mask_mem hm hl⟩) h v
  exact ⟨j, hj.fl hJ⟩
theorem keepLp_wf {M : ℕ} (hM : Mk M) : ∀ {L : Lp}, LpAll (fun z => Wf k z.pl) L → LpAll (fun z => Wf k z.pl) (L.keep M)
  | .nil, _ => trivial
  | .cons _ _, h => ⟨keepL_wf hM h.1, keepLp_wf hM h.2⟩
theorem keepLp_ok (hJ : Loc J) {m : ℕ} (hm : m ≤ k) : ∀ {L : Lp}, LpAll (fun z => Wf k z.pl) L → LpEx (fun z => Ex J z.pl) L → ∃ j : Fin (2 ^ m), LpEx (fun z => Ex J z.pl) (L.keep (mask m j (Nat.sub k m)))
  | .nil, _, v => v.elim
  | .cons _ _, h, .inl v => let ⟨j, hj⟩ := keepL_ok hJ hm h.1 v; ⟨j, .inl hj⟩
  | .cons _ _, h, .inr v => let ⟨j, hj⟩ := keepLp_ok hJ hm h.2 v; ⟨j, .inr hj⟩
/-- all units of a start pool are good: nothing in it is live -/
theorem runs_ok {I : Nat → Nat → Nat → FL → FL → FL → GL → Io} {E : Nat → GL → Nat} {C : Pol} (hJ : Loc J) (S : StepOk J K I C.kn C.km) (hE : TestOk K E C.kn C.km) {n f m : ℕ} (hm : m ≤ C.kn)
    (h1 : C.kn ≤ k) (h2 : k ≤ C.km) {P : FL} (w : Wf k P.pl) (h : ∀ j, j < 2 ^ m → (runU I E C n f m j k P).good = true) : ¬Ex J P.pl := by
  have : Nonempty (Fin (2 ^ m)) := ⟨⟨0, Nat.two_pow_pos m⟩⟩
  unfold runU at h
  refine fun v => (loop_fd (ι := Fin (2 ^ m)) hJ S hE ?_ n k P FL.zero FL.zero GL.zero .nil _ _ _ _ _ _ _ _ h1 h2 ⟨w, wf_zero k, wf_zero k, wfF_zero' k, trivial⟩ fun j => h j j.2).2.2 (.inl v)
  intro k P Z A F L oP oZ oA oF it nd fi er h1 h2 s h
  simp only [frc_eq] at h
  have hm : m ≤ k := hm.trans h1
  have M := fun j : Fin (2 ^ m) => mk_mask' m j (Nat.sub k m)
  have R := fun j : Fin (2 ^ m) => loop_fd (ι := Unit) hJ S hE stop_fd f k _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 ⟨keepL_wf (M j) s.P, keepL_wf (M j) s.Z, keepL_wf (M j) s.A, s.F, keepLp_wf (M j) s.L⟩ fun _ => h j
  have R0 := R ⟨0, Nat.two_pow_pos m⟩
  refine ⟨R0.1, R0.2.1, fun v => ?_⟩
  rcases v with v | v | v | v | v
  · obtain ⟨j, hj⟩ := keepL_ok hJ hm s.P v; exact (R j).2.2 (.inl hj)
  · obtain ⟨j, hj⟩ := keepL_ok hJ hm s.Z v; exact (R j).2.2 (.inr (.inl hj))
  · obtain ⟨j, hj⟩ := keepL_ok hJ hm s.A v; exact (R j).2.2 (.inr (.inr (.inl hj)))
  · exact R0.2.2 (.inr (.inr (.inr (.inl v))))
  · obtain ⟨j, hj⟩ := keepLp_ok hJ hm s.L v; exact (R j).2.2 (.inr (.inr (.inr (.inr hj))))
end T25.Lane
