import T25.LaneChoose
import T25.LanePrice
import T25.LaneApply
/-! One iteration: if some lane of the pools is live before, some lane is live afterwards. -/
namespace T25.Lane
open T25.Hull27 T25.Hull27.Atlas Finset
variable {T : Atlas} {s : ℕ → Label → ℕ} {bud : ℕ → ℕ} {φ : ℕ → Label} {n k l a b c x : ℕ} {P Z A : PL} {F : FF} {w : PL} {σ : Label → ℕ} {C0 : Gen.Cls} {W : GenW.Cls} {C : Tab} {v0 : Label}

/-- a finished lane is all of `T`: the labels 1 .. 25 are the vertices, the rows are the neighbours, the degrees are right -/
def Fin (T : Atlas) (w : FF) : Prop := ∃ φ : ℕ → Label, (∀ v, ∃ x, Lb 25 x ∧ φ x = v) ∧ (∀ x y, Lb 25 x → (w.q x).testBit y = true → Lb 25 y) ∧
  (∀ x y, Lb 25 x → Lb 25 y → (T.edge (φ x) (φ y) ↔ (w.q x).testBit y = true)) ∧ (∀ x, Lb 25 x → Gen.deg T (φ x) = 4 + letr w.l1 w.l0 x) ∧ w.u = 67108862

/-- `apply` (T25/LaneApply.lean) -/
structure App (T : Atlas) (s : ℕ → Label → ℕ) (bud : ℕ → ℕ) (v0 : Label) : Prop where
  wf : ∀ {k P}, Wf k P → Wf k (apply1 (ones k) P)
  old : ∀ {k l P}, Wf k P → (∀ c, ln P.x l ≠ 2 ^ c) → vw (apply1 (ones k) P) l = vw P l
  fit : ∀ {k l n a b c P φ}, Wf k P → l < 2 ^ k → ln P.x l = 2 ^ c → φ 1 = v0 → Fit T s bud φ n (vw P l) → Cho T φ n (vw P l) a b c →
    ∃ φ' n', φ' 1 = φ 1 ∧ Fit T s bud φ' n' (vw (apply1 (ones k) P) l) ∧ ln (apply1 (ones k) P).x l = 0

theorem app_all (X : Gen.Ctx T σ C0) (lone : Gen.Lone T v0) (s : ℕ → Label → ℕ) (bud : ℕ → ℕ) : App T s bud v0 :=
  ⟨apply_wf, fun h => apply_old h, fun h hl hx e F H => apply_fit X (e ▸ lone) h hl hx F H⟩

/-! ## closed labels get their degree -/
theorem cl_tab : ∀ (a4 a5 a6 a7 k2 k1 k0 : Bool), 4 ≤ 4 * k2.toNat + 2 * k1.toNat + k0.toNat →
    ((((a4 && !(a5 || (a6 || a7))) || (k2 && !(k1 || k0))) || ((a5 && !(a4 || (a6 || a7))) || ((k2 && (k1 || k0)) && !k1))) ||
      (((a6 && !(a4 || (a5 || a7))) || ((k2 && k1) && !k0)) || ((a7 && !(a4 || (a5 || a6))) || ((k2 && k1) && k0)))) = true := by decide
theorem settle_l2 (X : Gen.Ctx T σ C0) (h : Wf k P) (hl : l < 2 ^ k) (hx : ln P.x l = 0) (F : Fit T s bud φ n (vw P l)) (lb : Lb n x) (ho : (ln P.o1 l).testBit x = false) :
    (ln (settle (ones k) P).l2 l).testBit x = true := by
  by_cases x1 : x = 1
  · subst x1
    rw [settle_eq, settle1_eq]
    show (ln (Nat.lor P.l2 _) l).testBit 1 = true
    rw [bit_lor, show (ln P.l2 l).testBit 1 = true from F.l21]; rfl
  have h32 : x < 32 := by have := F.n25; have := lb.2; omega
  have f : ln (seF (ones k) P) l = 2 ^ 32 - 1 := by unfold seF; rw [ln_nt_mk (ok_nz k _) (mk_nz k _) hl, ln_nz h.okx h.lox, if_pos hx, if_pos rfl]
  have z : ∀ X, ln (Nat.land (seF (ones k) P) X) l = ln X l := fun X => by rw [ln_land, f]; exact (Nat.and_comm _ _).trans (and_f X l)
  have d : (T.nbr (φ x)).card = knw (vw P l) x := by
    rw [F.kn x lb x1]
    exact closed_deg X.ht.toRegular X.pure F lb fun y hy => by have := (F.o1 x).2 ⟨y, hy⟩; rw [show (vw P l).o1.testBit x = false from ho] at this; cases this
  have d4 : 4 ≤ (T.nbr (φ x)).card := X.ht.degree _
  rw [d] at d4
  have u : (ln P.u l).testBit x = true := (bit_u F x).2 lb
  rw [settle_eq, settle1_eq]
  show (ln (Nat.lor P.l2 _) l).testBit x = true
  cases e : (ln P.l2 l).testBit x
  · simp only [se4, se5, se6, se7, z, seC, bit_lor, bit_land, bit_dif, u, ho, e, Bool.true_and, Bool.not_false, Bool.false_or]
    exact cl_tab _ _ _ _ _ _ _ d4
  · rw [bit_lor, e]; rfl

/-! ## the lanes of `P` up to `choose` -/
theorem Fit.wx (F : Fit T s bud φ n w) (x : ℕ) : Fit T s bud φ n { w with x := x } := F.ch w.a w.b w.na w.nb x
theorem Fit.wx' {y : ℕ} (F : Fit T s bud φ n { w with x := y }) : Fit T s bud φ n w := F.wx w.x
theorem fit_u (F : Fit T s bud φ n w) : w.u ≠ 0 := by
  rw [F.u]; have := F.n8; have : 2 ^ 2 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega

/-- everything before the moves -/
noncomputable def pre (O k B : Nat) (C : Tab) (P : PL) : PL × Nat × Nat := choose O (price O k B C (settle O P))

theorem pre_wk (h : Wf k P) (B : Nat) (C : Tab) : Wk k (pre (ones k) k B C P).1 := choose_wk (price_wk (settle_wk h))

/-- a live lane stays live, or it is finished -/
theorem pre_ok (X : Gen.Ctx T σ C0) (lone : Gen.Lone T v0) (hk : k ≤ 16) (hC : TabOk k C (gOf W)) (K : GenW.Slk T s v0 W) (hb : ∀ j < 3, ∑ v, s j v ≤ bud j)
    (h : Wf k P) (H : Has (Liv T s bud v0) P l) (he : (pre (ones k) k (Nat.shiftLeft 32 k) C P).2.2 = 0) :
    (ln (pre (ones k) k (Nat.shiftLeft 32 k) C P).1.x l ≠ 0 ∧ Has (Liv T s bud v0) (pre (ones k) k (Nat.shiftLeft 32 k) C P).1 l) ∨
    (ln (price (ones k) k (Nat.shiftLeft 32 k) C (settle (ones k) P)).o1 l = 0 ∧ ln (price (ones k) k (Nat.shiftLeft 32 k) C (settle (ones k) P)).u l = 67108862 ∧
      Has (Liv T s bud v0) (pre (ones k) k (Nat.shiftLeft 32 k) C P).1 l ∧ Fin T (toF (vw (pre (ones k) k (Nat.shiftLeft 32 k) C P).1 l))) := by
  have r := X.ht.toRegular
  have hl := has_lt h H
  have w1 := settle_wk h
  have w2 := price_wk (B := Nat.shiftLeft 32 k) (C := C) w1
  unfold pre at he ⊢
  obtain ⟨hu, ⟨hx, φ, n, h1, F, _⟩ | ⟨c, hc, φ, n, h1, F, h2⟩⟩ := H
  · -- fresh
    subst h1
    obtain ⟨F1, x1⟩ := settle_fit X lone h hx F
    obtain ⟨b0, b1, p, e2, F2⟩ := price_vw r X.pure lone hk hC K hb F1 w1 hl
    have L2 : ∀ x, Lb n x → (ln P.o1 l).testBit x = false → (ln (settle (ones k) P).l2 l).testBit x = true := fun x lb ho => settle_l2 X h hl hx F lb ho
    have o12 : ln (settle (ones k) P).o1 l = ln P.o1 l := by
      refine Nat.eq_of_testBit_eq fun x => ?_
      rw [Bool.eq_iff_iff, show (ln (settle (ones k) P).o1 l).testBit x = true ↔ _ from F1.o1 x, show (ln P.o1 l).testBit x = true ↔ _ from F.o1 x]; rfl
    rw [← e2] at F2
    generalize hP2 : price (ones k) k (Nat.shiftLeft 32 k) C (settle (ones k) P) = P2 at he w2 e2 F2 ⊢
    have x2 : ln P2.x l = 0 := (congrArg PL.x e2).trans x1
    have o2 : ln P2.o1 l = ln (settle (ones k) P).o1 l := congrArg PL.o1 e2
    by_cases ho : ln P2.o1 l = 0
    · right
      obtain ⟨n25, on, ed⟩ := fit_done X F2 ho
      subst n25
      have cu : ∀ i, i ≠ .a → i ≠ .b → i ≠ .na → i ≠ .nb → i ≠ .x → ln ((choose (ones k) P2).1.get i) l = ln (P2.get i) l := fun i _ _ _ _ _ => by
        rw [choose_eq]; cases i <;> first | rfl | contradiction
      have cx : ln (choose (ones k) P2).1.x l = 0 := by
        have A0 : ln (cA (ones k) P2) l = 0 := ln_zero_of fun x => by
          rw [← Bool.not_eq_true]; intro q
          have := bit_cX (bit_lwb_le (gX w2) q)
          rw [ho, Nat.zero_testBit] at this; cases this
        have C0 : ln (cC (ones k) P2) l = 0 := ln_zero_of fun x => by unfold cC; rw [bit_dif, ho, Nat.zero_testBit]; rfl
        have ra : ln (cra (ones k) P2) l = 0 := by
          unfold cra
          rw [ln_nz ((gA w2).dif _).1 ((gA w2).dif _).2, if_pos]
          exact ln_zero_of fun x => by rw [bit_dif, A0, Nat.zero_testBit]; rfl
        have : ln (cN (ones k) P2) l = 0 := ln_zero_of fun x => by
          unfold cN cM
          simp only [bit_land, bit_lor, bit_dif, C0, ra, Nat.zero_testBit, Bool.false_and, Bool.and_false, Bool.or_false]
        rw [choose_eq]; show ln (Nat.lor P2.x _) l = 0
        rw [ln_lor, x2, this]; rfl
      have F3 : Fit T s bud φ 25 (vw (choose (ones k) P2).1 l) := by
        rw [choose_eq]; exact F2.ch _ _ _ _ _
      refine ⟨ho, F2.u, ⟨fit_u F3, .inl ⟨cx, φ, 25, rfl, F3, .inl cx⟩⟩, φ, on, fun x y hx q => (F3.dom x y ⟨hx, q⟩).2, fun x y hx hy => ?_, fun x hx => ?_, F3.u⟩
      · rw [ed x y hx hy]; exact ⟨fun q => q.2, fun q => ⟨hx, q⟩⟩
      · exact (F3.l2 x (by
          show (ln (choose (ones k) P2).1.l2 l).testBit x = true
          rw [choose_eq]; show (ln P2.l2 l).testBit x = true
          rw [show ln P2.l2 l = ln (settle (ones k) P).l2 l from congrArg PL.l2 e2]
          exact L2 x hx (by rw [← o12, ← o2, ho, Nat.zero_testBit]))).2
    · left
      obtain ⟨a, b, c, h1, h2, h3⟩ := choose_fit X lone w2 hl x2 F2 ho (by rw [he]; exact ln_zero l)
      exact ⟨ne_of_bit h1, fit_u h2, .inr ⟨c, h1, φ, n, rfl, h2, .inr ⟨a, b, c, h3⟩⟩⟩
  · -- waiting
    left
    have hx : ln P.x l ≠ 0 := ne_of_bit hc
    have F1 : Fit T s bud φ n (vw P l) := F.wx'
    have e1 := settle_old h hx (fit_qq F1)
    subst h1
    obtain ⟨b0, b1, p, e2, F2⟩ := price_vw r X.pure lone hk hC K hb (by rw [e1]; exact F1) w1 hl
    generalize hP2 : price (ones k) k (Nat.shiftLeft 32 k) C (settle (ones k) P) = P2 at he w2 e2 F2 ⊢
    have x2 : ln P2.x l = ln P.x l := (congrArg PL.x e2).trans (congrArg PL.x e1)
    have e3 := choose_old w2 (l := l) (by rw [x2]; exact hx)
    rw [e1] at e2 F2
    have e4 : vw (choose (ones k) P2).1 l = { vw P l with b0 := b0, b1 := b1, p := p } := e3.trans e2
    have x4 : ln (choose (ones k) P2).1.x l = ln P.x l := congrArg PL.x e4
    refine ⟨by rw [x4]; exact hx, by rw [show ln (choose (ones k) P2).1.u l = ln P.u l from congrArg PL.u e4]; exact hu, .inr ⟨c, by rw [x4]; exact hc, φ, n, rfl, ?_, ?_⟩⟩
    · rw [e4]; exact F2.wx _
    · rcases h2 with h2 | ⟨a, b, c', h2⟩
      · exact absurd h2 (Nat.two_pow_pos c).ne'
      · rw [e4]
        exact .inr ⟨a, b, c', ⟨h2.wa, h2.wb, h2.wx, h2.op, h2.na, h2.nb, h2.c25, h2.third, h2.o3⟩⟩

/-! ## finished lanes leave, dead lanes become free -/
theorem mk_fins (k : Nat) (P : PL) : Mk (fins (ones k) P) := mk_nt k (mk_nz k _)
theorem gF (h : Wk k P) : Gd k (Nat.lor (Nat.xor P.u (Nat.mul 67108862 (ones k))) P.o1) :=
  Gd.lor ⟨ok_xor (h.g .u).1 (ok_const (by decide) k), lo_xor (h.g .u).2 (lo_const (by decide) k)⟩ (h.g .o1)
theorem ln_fins (h : Wk k P) (l : Nat) : ln (fins (ones k) P) l ≠ 0 ↔ l < 2 ^ k ∧ ln P.u l = 67108862 ∧ ln P.o1 l = 0 := by
  rcases Nat.lt_or_ge l (2 ^ k) with hl | hl
  · unfold fins
    rw [ln_nt_mk (ok_nz k _) (mk_nz k _) hl, ln_nz (gF h).1 (gF h).2]
    have : ln (Nat.lor (Nat.xor P.u (Nat.mul 67108862 (ones k))) P.o1) l = 0 ↔ ln P.u l = 67108862 ∧ ln P.o1 l = 0 := by
      rw [ln_lor, ln_xor, ln_const (by decide), if_pos hl]
      refine (Nat.or_eq_zero_iff).trans (and_congr_left fun _ => ?_)
      exact Nat.xor_eq_zero_iff
    by_cases q : ln (Nat.lor (Nat.xor P.u (Nat.mul 67108862 (ones k))) P.o1) l = 0
    · rw [if_pos q]; simp [hl, this.1 q]
    · rw [if_neg q]; simp only [hl, true_and]; exact ⟨fun k => absurd rfl k, fun k => absurd (this.2 k) q⟩
  · rw [show ln (fins (ones k) P) l = 0 from ln_of_ok (ok_nt (ok_nz k _)) hl]; exact ⟨fun k => absurd rfl k, fun k => absurd k.1 (Nat.not_lt.2 hl)⟩
/-- lanes that go to `F` -/
def tkO (O : Nat) (P : PL) (F : FF) : Nat := Nat.land (fins O P) (Nat.land (nt O (nz O F.u)) (nt O (nz O P.p)))
/-- lanes that stay -/
def lvO (O : Nat) (P Q : PL) (F : FF) : Nat := Nat.lor (nz O Q.x) (dif (fins O P) (tkO O P F))
theorem mk_tkO (k : Nat) (P : PL) (F : FF) : Mk (tkO (ones k) P F) := mk_land (mk_fins k P) (mk_land (mk_nt k (mk_nz k _)) (mk_nt k (mk_nz k _)))
theorem mk_lvO (k : Nat) (P Q : PL) (F : FF) : Mk (lvO (ones k) P Q F) := mk_lor (mk_nz k _) (mk_dif (mk_fins k P) (mk_tkO k P F))
theorem ln_tkO (hF : WfF k F) (P : PL) (h : ln (tkO (ones k) P F) l ≠ 0) : ln (fins (ones k) P) l ≠ 0 ∧ ln F.u l = 0 := by
  unfold tkO at h
  rw [ln_land, ln_land] at h
  have h1 : ln (fins (ones k) P) l ≠ 0 := fun q => h (by rw [q]; exact Nat.zero_and _)
  have h2 : ln (nt (ones k) (nz (ones k) F.u)) l ≠ 0 := fun q => h (by rw [q]; exact (congrArg (Nat.land _) (Nat.zero_and _)).trans (Nat.and_zero _))
  refine ⟨h1, ?_⟩
  have hl : l < 2 ^ k := Nat.lt_of_not_le fun q => h2 (ln_of_ok (ok_nt (ok_nz k _)) q)
  rw [ln_nt_mk (ok_nz k _) (mk_nz k _) hl, ln_nz (X := F.u) (hF.ok' .u) (hF.lo' .u)] at h2
  by_contra q
  exact h2 (by rw [if_neg (by rw [if_neg q]; decide)])

theorem step_eq (O k B : Nat) (C : Tab) (d0 d1 d2 : Nat) (P Z A : PL) (F : FF) : step O k B C d0 d1 d2 P Z A F =
    step2 O d0 d1 d2 (suml (pc O (pre O k B C P).2.1)) (pre O k B C P).2.2
      (out O (pre O k B C P).1 F (tkO O (price O k B C (settle O P)) F) (lvO O (price O k B C (settle O P)) (pre O k B C P).1 F)).1 Z A
      (out O (pre O k B C P).1 F (tkO O (price O k B C (settle O P)) F) (lvO O (price O k B C (settle O P)) (pre O k B C P).1 F)).2 := rfl

theorem pre_u (O k B : Nat) (C : Tab) (P : PL) : (pre O k B C P).1.u = (price O k B C (settle O P)).u := rfl

/-- what `out` needs -/
theorem out_ht (h : Wf k P) (hF : WfF k F) (B : Nat) (C : Tab) : ∀ l, ln (tkO (ones k) (price (ones k) k B C (settle (ones k) P)) F) l ≠ 0 → ln (pre (ones k) k B C P).1.u l ≠ 0 ∧ ln F.u l = 0 := fun l q => by
  obtain ⟨q1, q2⟩ := ln_tkO hF _ q
  have := (ln_fins (price_wk (settle_wk h)) l).1 q1
  exact ⟨by rw [pre_u, this.2.1]; decide, q2⟩
theorem out_hv (h : Wf k P) (B : Nat) (C : Tab) (F : FF) : ∀ l, ln (lvO (ones k) (price (ones k) k B C (settle (ones k) P)) (pre (ones k) k B C P).1 F) l ≠ 0 → ln (pre (ones k) k B C P).1.u l ≠ 0 := fun l q e => by
  have w3 := pre_wk h B C
  have x0 := (w3.de l e).2
  have f0 : ln (fins (ones k) (price (ones k) k B C (settle (ones k) P))) l = 0 := by
    by_contra q
    have := (ln_fins (price_wk (settle_wk h)) l).1 q
    rw [pre_u, this.2.1] at e; exact absurd e (by decide)
  refine q (ln_zero_of fun x => ?_)
  unfold lvO
  rw [bit_lor, bit_dif, f0, ln_nz (X := (pre (ones k) k _ C P).1.x) (w3.g .x).1 (w3.g .x).2, if_pos x0, Nat.zero_testBit]; rfl

/-- the pools after one iteration are pools again -/
theorem step_wf (hP : Wf k P) (hZ : Wf k Z) (hA : Wf k A) (hF : WfF k F) (B : Nat) (C : Tab) (e0 e1 e2 : Nat) :
    Wf k (step (ones k) k B C (32 * e0) (32 * e1) (32 * e2) P Z A F).P ∧ Wf k (step (ones k) k B C (32 * e0) (32 * e1) (32 * e2) P Z A F).Z ∧
    Wf k (step (ones k) k B C (32 * e0) (32 * e1) (32 * e2) P Z A F).A ∧ WfF k (step (ones k) k B C (32 * e0) (32 * e1) (32 * e2) P Z A F).F := by
  have w3 := pre_wk hP B C
  obtain ⟨hP', hF'⟩ := out_wf w3.ok w3.lo hF (mk_tkO k _ F) (mk_lvO k (price (ones k) k B C (settle (ones k) P)) _ F) (out_ht hP hF B C) (out_hv hP B C F)
  rw [step_eq]
  have g1 := give_wf Mv.id hP' hA
  have g2 := give_wf (Mv.up e2) g1.1 g1.2
  have g3 := take_wf (Mv.dn e0) g2.1 hZ
  have g4 := take_wf (Mv.up e1) g3.1 g3.2
  exact ⟨apply_wf g4.1, g4.2, g2.2, hF'⟩

/-- a live lane stays live when the lanes with one choice take their step -/
theorem app_ok (H : App T s bud v0) (hP : Wf k P) (h : Ex (Liv T s bud v0) P) : Ex (Liv T s bud v0) (apply1 (ones k) P) := by
  obtain ⟨l, hu, h⟩ := h
  have hl : l < 2 ^ k := Nat.lt_of_not_le fun q => hu (ln_of_ok hP.oku q)
  by_cases one : ∃ c, ln P.x l = 2 ^ c
  · obtain ⟨c, hx⟩ := one
    rcases h with ⟨h0, -⟩ | ⟨c', hc, φ, n, h1, F, h2⟩
    · exact absurd (hx.symm.trans h0) (Nat.two_pow_pos c).ne'
    · rw [hx, Nat.testBit_two_pow, decide_eq_true_iff] at hc; subst hc
      have e : { vw P l with x := 2 ^ c } = vw P l := by rw [← hx]; rfl
      rw [e] at F h2
      rcases h2 with h2 | ⟨a, b, c', h2⟩
      · exact absurd (hx.symm.trans h2) (Nat.two_pow_pos c).ne'
      · have : c' = c := Nat.pow_right_injective (le_refl 2) (h2.wx.symm.trans hx)
        subst this
        obtain ⟨φ', n', q1, F', x'⟩ := H.fit hP hl hx h1 F h2
        exact ⟨l, fit_u F', .inl ⟨x', φ', n', q1.trans h1, F', .inl x'⟩⟩
  · have e := H.old hP (fun c q => one ⟨c, q⟩)
    exact ⟨l, has_mv (s := P) (l := l) (fun i => by
      have := congrArg (fun w => PL.get w i) e
      simpa only [vw, get_map] using this) ⟨hu, h⟩⟩

/-- the moves and the step -/
theorem step2_ok {Q : PL} {K : FF → Prop} (H : App T s bud v0) (hP : Wf k Q) (hZ : Wf k Z) (hA : Wf k A) (nd er e0 e1 e2 : Nat) (h : (Ex (Liv T s bud v0) Q ∨ Ex (Liv T s bud v0) A) ∨ Ex (Liv T s bud v0) Z ∨ ExF K F) :
    Ex (Liv T s bud v0) (step2 (ones k) (32 * e0) (32 * e1) (32 * e2) nd er Q Z A F).P ∨ Ex (Liv T s bud v0) (step2 (ones k) (32 * e0) (32 * e1) (32 * e2) nd er Q Z A F).Z ∨
    Ex (Liv T s bud v0) (step2 (ones k) (32 * e0) (32 * e1) (32 * e2) nd er Q Z A F).A ∨ ExF K (step2 (ones k) (32 * e0) (32 * e1) (32 * e2) nd er Q Z A F).F := by
  have g1 := give_wf Mv.id hP hA
  have g2 := give_wf (Mv.up e2) g1.1 g1.2
  have g3 := take_wf (Mv.dn e0) g2.1 hZ
  have g4 := take_wf (Mv.up e1) g3.1 g3.2
  have t : _ ∨ _ → _ := fun q => take_ok (J := Liv T s bud v0) (Mv.up e1) g3.1 g3.2 (take_ok (J := Liv T s bud v0) (Mv.dn e0) g2.1 hZ q)
  rcases h with h | h | h
  · rcases give_ok (Mv.up e2) g1.1 g1.2 (give_ok Mv.id hP hA h) with q | q
    · rcases t (.inl q) with q | q
      · exact .inl (app_ok H g4.1 q)
      · exact .inr (.inl q)
    · exact .inr (.inr (.inl q))
  · rcases t (.inr h) with q | q
    · exact .inl (app_ok H g4.1 q)
    · exact .inr (.inl q)
  · exact .inr (.inr (.inr h))

/-- **one iteration: some lane is live before, so some lane is live afterwards** -/
theorem step_ok (X : Gen.Ctx T σ C0) (lone : Gen.Lone T v0) (hk : k ≤ 16) (hC : TabOk k C (gOf W)) (K : GenW.Slk T s v0 W) (hb : ∀ j < 3, ∑ v, s j v ≤ bud j)
    (hP : Wf k P) (hZ : Wf k Z) (hA : Wf k A) (hF : WfF k F) (e0 e1 e2 : Nat) (he : (step (ones k) k (Nat.shiftLeft 32 k) C (32 * e0) (32 * e1) (32 * e2) P Z A F).er = 0)
    (h : Ex (Liv T s bud v0) P ∨ Ex (Liv T s bud v0) Z ∨ Ex (Liv T s bud v0) A ∨ ExF (Fin T) F) :
    Ex (Liv T s bud v0) (step (ones k) k (Nat.shiftLeft 32 k) C (32 * e0) (32 * e1) (32 * e2) P Z A F).P ∨ Ex (Liv T s bud v0) (step (ones k) k (Nat.shiftLeft 32 k) C (32 * e0) (32 * e1) (32 * e2) P Z A F).Z ∨
    Ex (Liv T s bud v0) (step (ones k) k (Nat.shiftLeft 32 k) C (32 * e0) (32 * e1) (32 * e2) P Z A F).A ∨ ExF (Fin T) (step (ones k) k (Nat.shiftLeft 32 k) C (32 * e0) (32 * e1) (32 * e2) P Z A F).F := by
  have H := app_all X lone s bud
  rw [step_eq] at he ⊢
  have he : (pre (ones k) k (Nat.shiftLeft 32 k) C P).2.2 = 0 := he
  have w3 := pre_wk hP (Nat.shiftLeft 32 k) C
  have w2 := price_wk (B := Nat.shiftLeft 32 k) (C := C) (settle_wk hP)
  have ht := out_ht hP hF (Nat.shiftLeft 32 k) C
  obtain ⟨hP', hF'⟩ := out_wf w3.ok w3.lo hF (mk_tkO k _ F) (mk_lvO k (price (ones k) k (Nat.shiftLeft 32 k) C (settle (ones k) P)) _ F) ht (out_hv hP _ C F)
  have o := out_ok (J := Liv T s bud v0) (K := Fin T) (P := (pre (ones k) k (Nat.shiftLeft 32 k) C P).1) (F := F) (mk_tkO k (price (ones k) k (Nat.shiftLeft 32 k) C (settle (ones k) P)) F)
    (mk_lvO k (price (ones k) k (Nat.shiftLeft 32 k) C (settle (ones k) P)) (pre (ones k) k (Nat.shiftLeft 32 k) C P).1 F) hF ht
  refine step2_ok H hP' hZ hA _ _ e0 e1 e2 ?_
  rcases h with ⟨l, h⟩ | h | h | h
  · have hl := has_lt hP h
    rcases pre_ok X lone hk hC K hb hP h he with ⟨x1, h1⟩ | ⟨o1, u1, h1, h2⟩
    · have lv : ln (lvO (ones k) (price (ones k) k (Nat.shiftLeft 32 k) C (settle (ones k) P)) (pre (ones k) k (Nat.shiftLeft 32 k) C P).1 F) l ≠ 0 := by
        unfold lvO; rw [ln_lor, ln_nz (X := (pre (ones k) k _ C P).1.x) (w3.g .x).1 (w3.g .x).2, if_neg x1]
        exact fun q => absurd (Nat.or_eq_zero_iff.1 q).1 (by decide)
      rcases o (.inl ⟨l, lv, h1⟩) with q | q
      · exact .inl (.inl q)
      · exact .inr (.inr q)
    · have fm := (ln_fins w2 l).2 ⟨hl, u1, o1⟩
      by_cases t : ln (tkO (ones k) (price (ones k) k (Nat.shiftLeft 32 k) C (settle (ones k) P)) F) l = 0
      · have lv : ln (lvO (ones k) (price (ones k) k (Nat.shiftLeft 32 k) C (settle (ones k) P)) (pre (ones k) k (Nat.shiftLeft 32 k) C P).1 F) l ≠ 0 := by
          unfold lvO; rw [ln_lor, ln_dif_mk (mk_fins k _) (mk_tkO k _ F), if_pos t]
          exact fun q => fm (Nat.or_eq_zero_iff.1 q).2
        rcases o (.inl ⟨l, lv, h1⟩) with q | q
        · exact .inl (.inl q)
        · exact .inr (.inr q)
      · rcases o (.inr (.inl ⟨l, t, h2⟩)) with q | q
        · exact .inl (.inl q)
        · exact .inr (.inr q)
  · exact .inr (.inl h)
  · exact .inl (.inr h)
  · rcases o (.inr (.inr h)) with q | q
    · exact .inl (.inl q)
    · exact .inr (.inr q)
end T25.Lane
