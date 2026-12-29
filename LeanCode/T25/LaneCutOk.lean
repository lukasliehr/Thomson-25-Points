import T25.LaneCut
import T25.LaneLoopOk
/-! Units as paths of cuts: if all units of a tree of cuts are good, then nothing in the start pool is live. -/
namespace T25.Lane
variable {J : PL → Prop} {K : FF → Prop} {k k' l lo len : ℕ}

/-! ## a cut -/
theorem ln_cutX (lo len X i : ℕ) : ln (cutX lo len X) i = if i < len then ln X (i + lo) else 0 := by
  unfold cutX
  have e : Nat.pred (Nat.shiftLeft 1 (Nat.mul 32 len)) = 2 ^ (32 * len) - 1 := by
    rw [show Nat.shiftLeft 1 (Nat.mul 32 len) = 2 ^ (32 * len) from by rw [shl_def, Nat.shiftLeft_eq, Nat.one_mul]; rfl]; rfl
  rw [e]
  apply Nat.eq_of_testBit_eq; intro b
  rw [bit_land, show Nat.mul 32 lo = 32 * lo from rfl, ln_down, bit_ln (2 ^ (32 * len) - 1), Nat.testBit_two_pow_sub_one]
  by_cases h : b < 32
  · by_cases h' : i < len
    · rw [if_pos h', decide_eq_true h, decide_eq_true (show 32 * i + b < 32 * len by omega)]; simp
    · rw [if_neg h', decide_eq_false (show ¬32 * i + b < 32 * len by omega)]; simp
  · rw [bit_ge (by omega)]
    split
    · rw [bit_ge (by omega)]; rfl
    · rw [Nat.zero_testBit]; rfl
theorem cut_ok (hl : len ≤ 2 ^ k') (X : ℕ) : Ok k' (cutX lo len X) := ok_of_ln fun i hi => by rw [ln_cutX, if_neg (by omega)]
theorem cut_lo {X : ℕ} (h : Lo X) : Lo (cutX lo len X) := fun i => by rw [ln_cutX]; split; exact h _; decide
theorem cut_dz {u X : ℕ} (h : Dz u X) : Dz (cutX lo len u) (cutX lo len X) := fun i e => by
  rw [ln_cutX] at e ⊢
  split
  · rename_i q; rw [if_pos q] at e; exact h _ e
  · rfl
theorem FL.cut_wf (hl : len ≤ 2 ^ k') {s : FL} (h : Wf k s.pl) : Wf k' (s.cut lo len).pl := by
  refine (wf_of (s := s.pl.map (cutX lo len)) (fun i => ?_) (fun i => ?_) (fun i => ?_)).fl <;> rw [get_map]
  · exact cut_ok hl _
  · exact cut_lo (h.lo' i)
  · exact cut_dz (h.dz i)
theorem Has.cut (hJ : Loc J) {s : FL} (h1 : lo ≤ l) (h2 : l < lo + len) (H : Has J s.pl l) : Has J (s.cut lo len).pl (l - lo) := by
  refine (has_mv (s := s.pl) (r := s.pl.map (cutX lo len)) (l := l) (l' := l - lo) (fun i => ?_) H).fl hJ
  rw [get_map, ln_cutX, if_pos (by omega), show l - lo + lo = l by omega]
def gCut (lo len : ℕ) (F : FF) : FF := ⟨fun i => cutX lo len (F.q i), cutX lo len F.l1, cutX lo len F.l0, cutX lo len F.p, cutX lo len F.b0, cutX lo len F.b1, cutX lo len F.u⟩
theorem gCut_get (F : FF) (i : IxF) : (gCut lo len F).get i = cutX lo len (F.get i) := by cases i <;> rfl
theorem gl_cut (F : T25.Lane.GL) : F.cut lo len = (gCut lo len F.ff).gl := rfl
theorem GL.cut_wf (hl : len ≤ 2 ^ k') {F : T25.Lane.GL} (h : WfF k F.ff) : WfF k' (F.cut lo len).ff := by
  rw [gl_cut]
  refine (wfF_of (F := gCut lo len F.ff) (fun i => ?_) (fun i => ?_) (fun i => ?_)).gl <;> rw [gCut_get]
  · exact cut_ok hl _
  · exact cut_lo (h.lo' i)
  · exact cut_dz (h.dz i)
def HasF (K : FF → Prop) (F : FF) (l : ℕ) : Prop := ln F.u l ≠ 0 ∧ K (vf F l)
theorem HasF.cut (hK : LocF K) {F : T25.Lane.GL} (h1 : lo ≤ l) (h2 : l < lo + len) (H : HasF K F.ff l) : HasF K (F.cut lo len).ff (l - lo) := by
  have e : vf (gCut lo len F.ff) (l - lo) = vf F.ff l := getF_ext fun i => by
    rw [get_vf, get_vf, gCut_get, ln_cutX, if_pos (by omega), show l - lo + lo = l by omega]
  refine ⟨?_, ?_⟩
  · rw [show ln (F.cut lo len).ff.u (l - lo) = ln F.ff.u l from congrArg FF.u e]; exact H.1
  · rw [gl_cut, vf_gl, e]; exact hK _ H.2
theorem Lp.cut_wf (hl : len ≤ 2 ^ k') : ∀ {L : Lp}, LpAll (fun z => Wf k z.pl) L → LpAll (fun z => Wf k' z.pl) (L.cut lo len)
  | .nil, _ => trivial
  | .cons _ _, h => ⟨FL.cut_wf hl h.1, Lp.cut_wf hl h.2⟩
theorem LpEx.cut (hJ : Loc J) (h1 : lo ≤ l) (h2 : l < lo + len) : ∀ {L : Lp}, LpEx (fun z => Has J z.pl l) L → LpEx (fun z => Has J z.pl (l - lo)) (L.cut lo len)
  | .nil, h => h.elim
  | .cons _ _, .inl h => .inl (h.cut hJ h1 h2)
  | .cons _ _, .inr h => .inr (LpEx.cut hJ h1 h2 h)
/-- lane `l` of some pool is live -/
def LvAt (J : PL → Prop) (K : FF → Prop) (P Z A : FL) (F : T25.Lane.GL) (L : Lp) (l : ℕ) : Prop := Has J P.pl l ∨ Has J Z.pl l ∨ Has J A.pl l ∨ HasF K F.ff l ∨ LpEx (fun z => Has J z.pl l) L
theorem LpEx.ex : ∀ {L : Lp}, LpEx (fun z => Ex J z.pl) L → ∃ l, LpEx (fun z => Has J z.pl l) L
  | .nil, h => h.elim
  | .cons _ _, .inl ⟨l, h⟩ => ⟨l, .inl h⟩
  | .cons _ _, .inr h => let ⟨l, h⟩ := LpEx.ex h; ⟨l, .inr h⟩
theorem LpEx.ex' : ∀ {L : Lp}, LpEx (fun z => Has J z.pl l) L → LpEx (fun z => Ex J z.pl) L
  | .nil, h => h.elim
  | .cons _ _, .inl h => .inl ⟨l, h⟩
  | .cons _ _, .inr h => .inr (LpEx.ex' h)
theorem lv_iff {P Z A : FL} {F : T25.Lane.GL} {L : Lp} : Lv J K P Z A F L ↔ ∃ l, LvAt J K P Z A F L l := by
  constructor
  · rintro (⟨l, h⟩ | ⟨l, h⟩ | ⟨l, h⟩ | ⟨l, h⟩ | h)
    exacts [⟨l, .inl h⟩, ⟨l, .inr (.inl h)⟩, ⟨l, .inr (.inr (.inl h))⟩, ⟨l, .inr (.inr (.inr (.inl h)))⟩, let ⟨l, h⟩ := LpEx.ex h; ⟨l, .inr (.inr (.inr (.inr h)))⟩]
  · rintro ⟨l, h | h | h | h | h⟩
    exacts [.inl ⟨l, h⟩, .inr (.inl ⟨l, h⟩), .inr (.inr (.inl ⟨l, h⟩)), .inr (.inr (.inr (.inl ⟨l, h⟩))), .inr (.inr (.inr (.inr (LpEx.ex' h))))]
theorem LvAt.cut (hJ : Loc J) (hK : LocF K) {P Z A : FL} {F : T25.Lane.GL} {L : Lp} (h1 : lo ≤ l) (h2 : l < lo + len) (H : LvAt J K P Z A F L l) :
    LvAt J K (P.cut lo len) (Z.cut lo len) (A.cut lo len) (F.cut lo len) (L.cut lo len) (l - lo) := by
  rcases H with h | h | h | h | h
  exacts [.inl (h.cut hJ h1 h2), .inr (.inl (h.cut hJ h1 h2)), .inr (.inr (.inl (h.cut hJ h1 h2))), .inr (.inr (.inr (.inl (h.cut hK h1 h2)))), .inr (.inr (.inr (.inr (h.cut hJ h1 h2))))]
theorem St.lt {P Z A : FL} {F : T25.Lane.GL} {L : Lp} (s : St k P Z A F L) (H : LvAt J K P Z A F L l) : l < 2 ^ k := by
  have g : ∀ {L : Lp}, LpAll (fun z => Wf k z.pl) L → LpEx (fun z => Has J z.pl l) L → l < 2 ^ k := fun {L} => by
    induction L with
    | nil => exact fun _ h => h.elim
    | cons z r ih => exact fun a h => h.elim (fun h => has_lt a.1 h) fun h => ih a.2 h
  rcases H with h | h | h | h | h
  exacts [has_lt s.P h, has_lt s.Z h, has_lt s.A h, Nat.lt_of_not_le fun q => h.1 (ln_of_ok (s.F.ok' .u) q), g s.L h]

/-! ## the tree -/
variable {I : Nat → Nat → Nat → FL → FL → FL → T25.Lane.GL → Io} {E : Nat → T25.Lane.GL → Nat} {C : Pol} {f : ℕ}
/-- what the good runs of a cut give for the interval of lanes -/
theorem cut_fd (hJ : Loc J) (hK : LocF K) {ι : Type} [Nonempty ι] {T : ι → Tl} (hT : Fd J K C.kn C.km T) {n w : ℕ} (hl : len ≤ 2 ^ k') (h1 : C.kn ≤ k') (h2 : k' ≤ C.km)
    {P Z A : FL} {F : T25.Lane.GL} {L : Lp} {oP oZ oA oF it nd fi er : ℕ} (s : St k P Z A F L)
    (h : ∀ j, (cutT ⟨n, w, lo, len, k'⟩ (T j) k P Z A F L oP oZ oA oF it nd fi er).good = true) : k = w ∧ fi = 0 ∧ er = 0 ∧ ∀ l, lo ≤ l → l < lo + len → ¬LvAt J K P Z A F L l := by
  unfold cutT at h
  simp only [frc_eq] at h
  rcases all_ite h with ⟨c, h⟩ | ⟨-, h⟩
  · obtain ⟨a, b, n⟩ := hT _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 ⟨FL.cut_wf hl s.P, FL.cut_wf hl s.Z, FL.cut_wf hl s.A, GL.cut_wf hl s.F, Lp.cut_wf hl s.L⟩ h
    exact ⟨Nat.eq_of_beq_eq_true c, a, b, fun l l1 l2 q => n (lv_iff.2 ⟨_, q.cut hJ hK l1 l2⟩)⟩
  · cases (good_iff.1 (h (Classical.arbitrary ι))).1
theorem chk_ne {kn km : ℕ} : ∀ (t : Kd) (n w a : ℕ), t.chk kn km w a = true → a < 2 ^ w → t.paths n w ≠ []
  | .nil, _, w, a, h, q => absurd (Nat.le_of_ble_eq_true h) (Nat.not_le.2 q)
  | .leaf _ _ _ _, _, _, _, _, _ => List.cons_ne_nil _ _
  | .node lo len k n' w' t r, n, w, a, h, q => by
    have h : (_ && (Kd.chk kn km t w' 0 && _)) = true := h
    have h := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).2).1
    have i := chk_ne t n' w' 0 h (Nat.two_pow_pos _)
    show (t.paths n' w').map _ ++ _ ≠ []
    intro e
    exact i (List.map_eq_nil_iff.1 (List.append_eq_nil_iff.1 e).1)
theorem path_shape : ∀ (t : Kd) (n w : ℕ) (p : List Cu), p ∈ t.paths n w → ∃ c cs, p = c :: cs ∧ c.n = n
  | .nil, _, _, _, h => absurd h (List.not_mem_nil)
  | .leaf _ _ _ r, n, w, p, h => by
    rcases List.mem_cons.1 h with h | h
    · exact ⟨_, _, h, rfl⟩
    · exact path_shape r n w p h
  | .node _ _ _ _ _ _ r, n, w, p, h => by
    rcases List.mem_append.1 h with h | h
    · obtain ⟨q, _, rfl⟩ := List.mem_map.1 h; exact ⟨_, _, rfl, rfl⟩
    · exact path_shape r n w p h
/-- the runs of a path, begun after the first `n` iterations -/
noncomputable def tailT (I : Nat → Nat → Nat → FL → FL → FL → T25.Lane.GL → Io) (E : Nat → T25.Lane.GL → Nat) (C : Pol) (f : ℕ) : List Cu → Tl
  | [] => stop
  | c :: cs => cutT c (pathT I E C f cs)
theorem path_loop {t : Kd} {n w : ℕ} {p : List Cu} (h : p ∈ t.paths n w) : pathT I E C f p = loop I E C (tailT I E C f p) n := by
  obtain ⟨c, cs, rfl, rfl⟩ := path_shape t n w p h; rfl
theorem tree_ok (hJ : Loc J) (hK : LocF K) (S : StepOk J K I C.kn C.km) (hE : TestOk K E C.kn C.km) : ∀ (t : Kd) (n w a : ℕ), t.chk C.kn C.km w a = true →
    ∀ k P Z A F L oP oZ oA oF it nd fi er, St k P Z A F L → (∀ p ∈ t.paths n w, (tailT I E C f p k P Z A F L oP oZ oA oF it nd fi er).good = true) →
      (t.paths n w ≠ [] → k = w ∧ fi = 0 ∧ er = 0) ∧ ∀ l, a ≤ l → l < 2 ^ w → ¬LvAt J K P Z A F L l
  | .nil, n, w, a, hc => fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun h => absurd rfl h, fun l h1 h2 => absurd (Nat.le_of_ble_eq_true hc) (by have : Nat.pow 2 w = 2 ^ w := rfl; omega)⟩
  | .leaf lo len k' r, n, w, a, hc => fun k P Z A F L oP oZ oA oF it nd fi er s h => by
    have hc : ((Nat.ble lo a && (Nat.ble len (Nat.pow 2 k') && (Nat.ble C.kn k' && Nat.ble k' C.km))) && r.chk C.kn C.km w (lo + len)) = true := hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨c1, c2, c3, c4⟩, c5⟩ := hc
    obtain ⟨e1, e2, e3, x⟩ := cut_fd (ι := Unit) (oP := oP) (oZ := oZ) (oA := oA) (oF := oF) hJ hK (loop_fd hJ S hE stop_fd f) (Nat.le_of_ble_eq_true c2) (Nat.le_of_ble_eq_true c3) (Nat.le_of_ble_eq_true c4) s fun _ => h _ (List.mem_cons_self ..)
    have i := tree_ok hJ hK S hE r n w (lo + len) c5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s fun p hp => h p (List.mem_cons_of_mem _ hp)
    refine ⟨fun _ => ⟨e1, e2, e3⟩, fun l h1 h2 => ?_⟩
    rcases Nat.lt_or_ge l (lo + len) with q | q
    · exact x l ((Nat.le_of_ble_eq_true c1).trans h1) q
    · exact i.2 l q h2
  | .node lo len k' n' w' t r, n, w, a, hc => fun k P Z A F L oP oZ oA oF it nd fi er s h => by
    have hc : ((Nat.ble lo a && (Nat.ble len (Nat.pow 2 k') && (Nat.ble C.kn k' && Nat.ble k' C.km))) && (t.chk C.kn C.km w' 0 && r.chk C.kn C.km w (lo + len))) = true := hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨c1, c2, c3, c4⟩, c6, c5⟩ := hc
    have ne := chk_ne t n' w' 0 c6 (Nat.two_pow_pos _)
    have : Nonempty {p // p ∈ t.paths n' w'} := let ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ ne; ⟨⟨p, hp⟩⟩
    have G : Fd J K C.kn C.km fun p : {p // p ∈ t.paths n' w'} => tailT I E C f p.1 := fun k P Z A F L oP oZ oA oF it nd fi er _ _ s h => by
      obtain ⟨g1, g2⟩ := tree_ok hJ hK S hE t n' w' 0 c6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s fun p hp => h ⟨p, hp⟩
      obtain ⟨g3, g4, g5⟩ := g1 ne
      refine ⟨g4, g5, fun v => ?_⟩
      obtain ⟨l, hl⟩ := lv_iff.1 v
      exact g2 l (Nat.zero_le _) (g3 ▸ s.lt hl) hl
    obtain ⟨e1, e2, e3, x⟩ := cut_fd (n := n) (w := w) (oP := oP) (oZ := oZ) (oA := oA) (oF := oF) hJ hK (loop_fd hJ S hE G n') (Nat.le_of_ble_eq_true c2) (Nat.le_of_ble_eq_true c3) (Nat.le_of_ble_eq_true c4) s fun p => by
      have g : (cutT ⟨n, w, lo, len, k'⟩ (pathT I E C f p.1) k P Z A F L oP oZ oA oF it nd fi er).good = true := h _ (List.mem_append_left _ (List.mem_map_of_mem p.2))
      rw [path_loop p.2] at g; exact g
    have i := tree_ok hJ hK S hE r n w (lo + len) c5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s fun p hp => h p (List.mem_append_right _ hp)
    refine ⟨fun _ => ⟨e1, e2, e3⟩, fun l h1 h2 => ?_⟩
    rcases Nat.lt_or_ge l (lo + len) with q | q
    · exact x l ((Nat.le_of_ble_eq_true c1).trans h1) q
    · exact i.2 l q h2
theorem allL_iff {α : Type} {p : α → Prop} : ∀ {l : List α}, AllL p l ↔ ∀ a ∈ l, p a
  | [] => ⟨fun _ _ h => absurd h List.not_mem_nil, fun _ => trivial⟩
  | a :: l => by
    show p a ∧ AllL p l ↔ _
    rw [allL_iff (l := l), List.forall_mem_cons]
/-- **all units of a tree of cuts are good: nothing in the start pool is live** -/
theorem cuts_ok (hJ : Loc J) (hK : LocF K) (S : StepOk J K I C.kn C.km) (hE : TestOk K E C.kn C.km) {t : Kd} {n w : ℕ} (hc : t.chk C.kn C.km w 0 = true)
    (h1 : C.kn ≤ k) (h2 : k ≤ C.km) {P : FL} (wP : Wf k P.pl) (h : AllL (fun p => (runP I E C f k P p).good = true) (t.paths n w)) : ¬Ex J P.pl := by
  have h := allL_iff.1 h
  have ne := chk_ne t n w 0 hc (Nat.two_pow_pos _)
  have : Nonempty {p // p ∈ t.paths n w} := let ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ ne; ⟨⟨p, hp⟩⟩
  have G : Fd J K C.kn C.km fun p : {p // p ∈ t.paths n w} => tailT I E C f p.1 := fun k P Z A F L oP oZ oA oF it nd fi er _ _ s h => by
    obtain ⟨g1, g2⟩ := tree_ok hJ hK S hE t n w 0 hc _ _ _ _ _ _ _ _ _ _ _ _ _ _ s fun p hp => h ⟨p, hp⟩
    obtain ⟨g3, g4, g5⟩ := g1 ne
    refine ⟨g4, g5, fun v => ?_⟩
    obtain ⟨l, hl⟩ := lv_iff.1 v
    exact g2 l (Nat.zero_le _) (g3 ▸ s.lt hl) hl
  refine fun v => (loop_fd hJ S hE G n k P FL.zero FL.zero GL.zero .nil (cnt (ones k) P.u) 0 0 0 0 0 0 0 h1 h2 ⟨wP, wf_zero k, wf_zero k, wfF_zero' k, trivial⟩ fun p => ?_).2.2 (.inl v)
  have g : (pathT I E C f p.1 k P FL.zero FL.zero GL.zero .nil (cnt (ones k) P.u) 0 0 0 0 0 0 0).good = true := h p.1 p.2
  rw [path_loop p.2] at g; exact g
/-- a root that is one unit -/
theorem one_ok (hJ : Loc J) (S : StepOk J K I C.kn C.km) (hE : TestOk K E C.kn C.km) (h1 : C.kn ≤ k) (h2 : k ≤ C.km) {P : FL} (wP : Wf k P.pl) (h : (runP I E C f k P []).good = true) : ¬Ex J P.pl :=
  fun v => (loop_fd (ι := Unit) hJ S hE stop_fd f k P FL.zero FL.zero GL.zero .nil (cnt (ones k) P.u) 0 0 0 0 0 0 0 h1 h2 ⟨wP, wf_zero k, wf_zero k, wfF_zero' k, trivial⟩ fun _ => h).2.2 (.inl v)
end T25.Lane
