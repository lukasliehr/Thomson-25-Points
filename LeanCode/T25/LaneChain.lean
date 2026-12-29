import T25.LaneChainK
import T25.LaneRoots
/-! A chain of stored states closes its start pool. -/
namespace T25.Lane
open T25.Hull27 T25.Hull27.Atlas
variable {J : PL → Prop} {K : FF → Prop} {k : ℕ}
theorem eqP_ok {a b : FL} (h : eqP a b = true) : a = b := by
  unfold eqP at h; simp only [Bool.and_eq_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62, h63, h64, h65, h66, h67⟩ := h
  cases a; cases b
  simp only [FL.mk.injEq]
  exact ⟨Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5, Nat.eq_of_beq_eq_true h6, Nat.eq_of_beq_eq_true h7, Nat.eq_of_beq_eq_true h8, Nat.eq_of_beq_eq_true h9, Nat.eq_of_beq_eq_true h10, Nat.eq_of_beq_eq_true h11, Nat.eq_of_beq_eq_true h12, Nat.eq_of_beq_eq_true h13, Nat.eq_of_beq_eq_true h14, Nat.eq_of_beq_eq_true h15, Nat.eq_of_beq_eq_true h16, Nat.eq_of_beq_eq_true h17, Nat.eq_of_beq_eq_true h18, Nat.eq_of_beq_eq_true h19, Nat.eq_of_beq_eq_true h20, Nat.eq_of_beq_eq_true h21, Nat.eq_of_beq_eq_true h22, Nat.eq_of_beq_eq_true h23, Nat.eq_of_beq_eq_true h24, Nat.eq_of_beq_eq_true h25, Nat.eq_of_beq_eq_true h26, Nat.eq_of_beq_eq_true h27, Nat.eq_of_beq_eq_true h28, Nat.eq_of_beq_eq_true h29, Nat.eq_of_beq_eq_true h30, Nat.eq_of_beq_eq_true h31, Nat.eq_of_beq_eq_true h32, Nat.eq_of_beq_eq_true h33, Nat.eq_of_beq_eq_true h34, Nat.eq_of_beq_eq_true h35, Nat.eq_of_beq_eq_true h36, Nat.eq_of_beq_eq_true h37, Nat.eq_of_beq_eq_true h38, Nat.eq_of_beq_eq_true h39, Nat.eq_of_beq_eq_true h40, Nat.eq_of_beq_eq_true h41, Nat.eq_of_beq_eq_true h42, Nat.eq_of_beq_eq_true h43, Nat.eq_of_beq_eq_true h44, Nat.eq_of_beq_eq_true h45, Nat.eq_of_beq_eq_true h46, Nat.eq_of_beq_eq_true h47, Nat.eq_of_beq_eq_true h48, Nat.eq_of_beq_eq_true h49, Nat.eq_of_beq_eq_true h50, Nat.eq_of_beq_eq_true h51, Nat.eq_of_beq_eq_true h52, Nat.eq_of_beq_eq_true h53, Nat.eq_of_beq_eq_true h54, Nat.eq_of_beq_eq_true h55, Nat.eq_of_beq_eq_true h56, Nat.eq_of_beq_eq_true h57, Nat.eq_of_beq_eq_true h58, Nat.eq_of_beq_eq_true h59, Nat.eq_of_beq_eq_true h60, Nat.eq_of_beq_eq_true h61, Nat.eq_of_beq_eq_true h62, Nat.eq_of_beq_eq_true h63, Nat.eq_of_beq_eq_true h64, Nat.eq_of_beq_eq_true h65, Nat.eq_of_beq_eq_true h66, Nat.eq_of_beq_eq_true h67⟩
theorem eqG_ok {a b : T25.Lane.GL} (h : eqG a b = true) : a = b := by
  unfold eqG at h; simp only [Bool.and_eq_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30⟩ := h
  cases a; cases b
  simp only [GL.mk.injEq]
  exact ⟨Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5, Nat.eq_of_beq_eq_true h6, Nat.eq_of_beq_eq_true h7, Nat.eq_of_beq_eq_true h8, Nat.eq_of_beq_eq_true h9, Nat.eq_of_beq_eq_true h10, Nat.eq_of_beq_eq_true h11, Nat.eq_of_beq_eq_true h12, Nat.eq_of_beq_eq_true h13, Nat.eq_of_beq_eq_true h14, Nat.eq_of_beq_eq_true h15, Nat.eq_of_beq_eq_true h16, Nat.eq_of_beq_eq_true h17, Nat.eq_of_beq_eq_true h18, Nat.eq_of_beq_eq_true h19, Nat.eq_of_beq_eq_true h20, Nat.eq_of_beq_eq_true h21, Nat.eq_of_beq_eq_true h22, Nat.eq_of_beq_eq_true h23, Nat.eq_of_beq_eq_true h24, Nat.eq_of_beq_eq_true h25, Nat.eq_of_beq_eq_true h26, Nat.eq_of_beq_eq_true h27, Nat.eq_of_beq_eq_true h28, Nat.eq_of_beq_eq_true h29, Nat.eq_of_beq_eq_true h30⟩
theorem eqL_ok : ∀ {L M : Lp}, eqL L M = true → L = M
  | .nil, .nil, _ => rfl
  | .nil, .cons _ _, h => Bool.noConfusion h
  | .cons _ _, .nil, h => Bool.noConfusion h
  | .cons z r, .cons y s, h => by
    have h : (eqP z y && eqL r s) = true := h
    rw [Bool.and_eq_true] at h
    rw [eqP_ok h.1, eqL_ok h.2]
variable {I : Nat → Nat → Nat → FL → FL → FL → T25.Lane.GL → Io} {E : Nat → T25.Lane.GL → Nat} {C : Pol}
/-- nothing is live in a stored state that starts a chain -/
theorem Dd.dead (hJ : Loc J) (H : StepOk J K I C.kn C.km) (hE : TestOk K E C.kn C.km) {S : Ck} (d : Dd I E C S) :
    C.kn ≤ S.k → S.k ≤ C.km → St S.k S.P S.Z S.A S.F S.L → ¬Lv J K S.P S.Z S.A S.F S.L := by
  induction d with
  | @fin S n g => exact fun h1 h2 s => (loop_fd (ι := Unit) hJ H hE stop_fd n S.k S.P S.Z S.A S.F S.L S.oP S.oZ S.oA S.oF S.it 0 0 0 h1 h2 s fun _ => g).2.2
  | @run S S' n g d ih =>
    intro h1 h2 s
    have G : Fd J K C.kn C.km fun _ : Unit => cmpT S' := fun k P Z A F L oP oZ oA oF it nd fi er k1 k2 s h => by
      obtain ⟨e, e1, e2⟩ := good_iff.1 (h ())
      have e : ite' (Nat.beq k S'.k && (eqP P S'.P && (eqP Z S'.Z && (eqP A S'.A && (eqG F S'.F && eqL L S'.L))))) 1 0 = 1 := e
      generalize hb : (Nat.beq k S'.k && (eqP P S'.P && (eqP Z S'.Z && (eqP A S'.A && (eqG F S'.F && eqL L S'.L))))) = b at e
      cases b with
      | false => cases e
      | true =>
        simp only [Bool.and_eq_true] at hb
        obtain ⟨a0, a1, a2, a3, a4, a5⟩ := hb
        have a0 := Nat.eq_of_beq_eq_true a0
        have a1 := eqP_ok a1
        have a2 := eqP_ok a2
        have a3 := eqP_ok a3
        have a4 := eqG_ok a4
        have a5 := eqL_ok a5
        subst a0 a1 a2 a3 a4 a5
        exact ⟨e1, e2, ih k1 k2 s⟩
    exact (loop_fd (ι := Unit) hJ H hE G n S.k S.P S.Z S.A S.F S.L S.oP S.oZ S.oA S.oF S.it 0 0 0 h1 h2 s fun _ => g).2.2
  | @tst S g d ih =>
    intro h1 h2 s v
    have q := ih h1 h2 ⟨s.P, s.Z, s.A, wfF_zero' S.k, s.L⟩
    rcases v with v | v | v | v | v
    exacts [q (.inl v), q (.inr (.inl v)), q (.inr (.inr (.inl v))), hE S.k S.F h1 h2 s.F (Nat.eq_of_beq_eq_true g) v, q (.inr (.inr (.inr (.inr v))))]
/-- a chain from the start pool `P`: nothing in `P` is live -/
theorem chain_ok (hJ : Loc J) (H : StepOk J K I C.kn C.km) (hE : TestOk K E C.kn C.km) (h1 : C.kn ≤ k) (h2 : k ≤ C.km) {P : FL} (wP : Wf k P.pl) (d : Dd I E C (Ck.start k P)) : ¬Ex J P.pl :=
  fun v => d.dead hJ H hE h1 h2 ⟨wP, wf_zero k, wf_zero k, wfF_zero' k, trivial⟩ (.inl v)
theorem tst0_ok {kn km : ℕ} (h : TestOk K E kn km) : TestOk K (tst0 E) kn km := fun k F h1 h2 w e => by
  unfold tst0 at e
  generalize hb : Nat.beq F.u 0 = b at e
  cases b with
  | false => exact h k F h1 h2 w e
  | true =>
    rintro ⟨l, hl, -⟩
    apply hl
    rw [show F.ff.u = 0 from Nat.eq_of_beq_eq_true hb, ln_zero]
variable {W : GenW.Cls} {P : Atlas → Prop} {N : List ℕ} {R : List (List ℕ)} {Ct : ℕ → Tab} {S : FL}
theorem ClsOk.test0 (H : ClsOk W P N Ct I E C) : ClsOk W P N Ct I (tst0 E) C := ⟨H.km, H.tab, H.it, fun T X c n p => tst0_ok (H.test T X c n p)⟩
/-- **roots with a chain** -/
theorem ClsOk.chain (H : ClsOk W P N Ct I E C) (h1 : C.kn ≤ k) (h2 : k ≤ C.km) (hk : R.length ≤ 2 ^ k) (h : rootsB W N R S.pl = true) (d : Dd I E C (Ck.start k S)) : ShutsP W P N R :=
  H.none hk h fun T σ v0 w s e => chain_ok (loc_liv T σ (budOf W) v0) s e h1 h2 w d
end T25.Lane
