import T25.LaneApplyG
/-! `apply`, third part: the state with the new face a → b → c → a is a part of the triangulation. -/
namespace T25.Lane
open T25.Hull27 T25.Hull27.Atlas Finset
variable {T : Atlas} {s : ℕ → Label → ℕ} {bud : ℕ → ℕ} {φ : ℕ → Label} {n k l a b c x y : ℕ} {P w w' : PL} {α β : Bool} {σ : Label → ℕ} {C0 : Gen.Cls}

/-- a choice `c` with a label is the third vertex, whatever its label -/
theorem Cho.old (H : Cho T φ n w a b c) (h : Lb n c) : φ c = T.turn (φ a) (φ b) := by
  rcases H.third with q | q
  · exact q.2
  · unfold Lb at h; omega
theorem cho_fc (r : T.Regular) (p : T.Pure) (F : Fit T s bud φ n w) (H : Cho T φ n w a b c) : Fc n w a b c := by
  have e : T.edge (φ a) (φ b) := r.rev (F.edge _ _ H.op.1)
  obtain ⟨t1, t2, t3, t4⟩ := tri_of r p e
  have la := (F.dom _ _ H.op.1).2
  have lb := (F.dom _ _ H.op.1).1
  exact {
    dom := F.dom, n25 := F.n25, ba := H.op.1, nab := H.op.2, la := la, lb := lb, c25 := H.c25
    nbc := fun h => H.op.2 (face_of F h la (by rw [H.old (F.dom _ _ h).2, t3])).2
    nca := fun h => H.op.2 (face_of F h lb (by rw [H.old (F.dom _ _ h).1, t4])).1
    ab := fun q => r.ne e (by rw [q])
    bc := fun q => r.ne t1 (by rw [← H.old (q ▸ lb), q])
    ac := fun q => r.ne t2 (by rw [← H.old (q ▸ la), q])
    c1 := by rcases H.third with q | q; exact q.1.1; omega }
/-- a label that is the choice has an open dart -/
theorem cho_open (r : T.Regular) (p : T.Pure) (F : Fit T s bud φ n w) (H : Cho T φ n w a b c) (h : Lb n c) : ∃ y, opn w c y := by
  by_contra q
  rw [not_exists] at q
  have K := cho_fc r p F H
  have e : T.edge (φ a) (φ b) := r.rev (F.edge _ _ H.op.1)
  have t2 := (tri_of r p e).2.1
  obtain ⟨y, hy, e⟩ := closed_all r p F h q (v := φ a) (by rw [H.old h]; exact t2)
  have := F.inj _ _ (nbd_lb F hy).2 K.la e; subst this
  rcases (mem_nbd F).1 hy with g | g
  · exact K.nca g
  · exact K.nca ((no_open r p F q).2 g)
/-- the stored bits for "one", "two open darts", from the number `N` before to `N'` after -/
theorem od_bits {N N' : ℕ} {d i : Bool} (h : N' + d.toNat = N + i.toNat) (h2 : N ≤ 2) (hi : i = true → d = false ∧ N ≤ 1) :
    N' ≤ 2 ∧ ((decide (1 ≤ N) ^^ (d && !decide (2 ≤ N))) || i) = decide (1 ≤ N') ∧ ((decide (2 ≤ N) ^^ (d && decide (2 ≤ N))) || (i && decide (1 ≤ N))) = decide (2 ≤ N') := by
  cases d <;> cases i
  · obtain rfl : N' = N := h
    refine ⟨h2, ?_, ?_⟩ <;> simp
  · obtain rfl : N' = N + 1 := h
    have := (hi rfl).2
    have : N = 0 ∨ N = 1 := by omega
    rcases this with rfl | rfl <;> decide
  · obtain rfl : N = N' + 1 := h.symm
    have : N' = 0 ∨ N' = 1 := by omega
    rcases this with rfl | rfl <;> decide
  · cases (hi rfl).1
theorem new_fit (X : Gen.Ctx T σ C0) (lone : Gen.Lone T (φ 1)) (F : Fit T s bud φ n w) (H : Cho T φ n w a b c) (W : Nw w w' a b c (!w.na.testBit c) (!w.nb.testBit c)) :
    ∃ φ' n', φ' 1 = φ 1 ∧ Fit T s bud φ' n' w' := by
  have r := X.ht.toRegular
  have p := X.pure
  have K := cho_fc r p F H
  have hα : (!w.na.testBit c) = true ↔ ¬cov w a c := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, H.na, mem_nbd F, or_iff_left K.nca]
  have hβ : (!w.nb.testBit c) = true ↔ ¬cov w c b := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, H.nb, mem_nbd F, or_iff_right K.nbc]
  have hο : w.o2.testBit c = true → ¬((!w.na.testBit c) = true ∧ (!w.nb.testBit c) = true) := fun q => by
    rintro ⟨h1, h2⟩
    rw [Bool.not_eq_true', ← Bool.not_eq_true] at h1 h2
    rcases H.o3 q with g | g
    · exact h1 ((H.na c).2 g)
    · exact h2 ((H.nb c).2 g)
  generalize (!w.na.testBit c) = α at *
  generalize (!w.nb.testBit c) = β at *
  have e : T.edge (φ a) (φ b) := r.rev (F.edge _ _ H.op.1)
  obtain ⟨t1, t2, t3, t4⟩ := tri_of r p e
  -- names and number of labels
  obtain ⟨φ', hφ⟩ : ∃ φ' : ℕ → Label, φ' = fun x => if x = c then T.turn (φ a) (φ b) else φ x := ⟨_, rfl⟩
  obtain ⟨n', hn'⟩ : ∃ n', n' = max n c := ⟨_, rfl⟩
  have cn : c = n + 1 ∨ Lb n c := by rcases H.third with q | q; exact .inr q.1; exact .inl q.1
  have hn : ∀ x, Lb n' x ↔ Lb n x ∨ x = c := fun x => by
    have := K.c1; unfold Lb at *; omega
  have fc : φ' c = T.turn (φ a) (φ b) := by rw [hφ]; exact if_pos rfl
  have fo : ∀ x, Lb n x → φ' x = φ x := fun x h => by
    by_cases q : x = c
    · subst q; rw [fc, H.old h]
    · rw [hφ]; exact if_neg q
  have fa := fo a K.la; have fb := fo b K.lb
  have up : ∀ {x}, Lb n x → Lb n' x := fun h => (hn _).2 (.inl h)
  have lc : Lb n' c := (hn c).2 (.inr rfl)
  have n25 : n' ≤ 25 := by have := F.n25; have := K.c25; omega
  have n8 : 8 ≤ n' := by have := F.n8; omega
  -- closed darts
  have V : Cv w w' a b c := fun x y => by
    have A : ∀ {x y}, (x = a ∧ y = b) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = a) → 1 ≤ x ∧ x ≤ 25 := fun {x y} q => by
      have := K.c1; have := K.c25; have := K.la; have := K.lb; have := K.n25; unfold Lb at *; omega
    unfold cov
    constructor
    · rintro ⟨h1, h2⟩
      rcases (W.q x y h1.2).1 h2 with q | q
      · exact .inl ⟨h1, q⟩
      · exact .inr q
    · rintro (q | q)
      · exact ⟨q.1, (W.q x y q.1.2).2 (.inl q.2)⟩
      · exact ⟨A q, (W.q x y (A q).2).2 (.inr q)⟩
  have D := K.dm
  have D' := K.dm' V
  have dom : ∀ x y, cov w' x y → Lb n' x ∧ Lb n' y := fun x y h => by
    rcases (V x y).1 h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨up (F.dom _ _ h).1, up (F.dom _ _ h).2⟩
    · exact ⟨up K.la, up K.lb⟩
    · exact ⟨up K.lb, lc⟩
    · exact ⟨lc, up K.la⟩
  have edge : ∀ x y, cov w' x y → T.edge (φ' x) (φ' y) := fun x y h => by
    rcases (V x y).1 h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [fo _ (F.dom _ _ h).1, fo _ (F.dom _ _ h).2]; exact F.edge _ _ h
    · rw [fa, fb]; exact e
    · rw [fb, fc]; exact t1
    · rw [fc, fa]; exact t2
  have inj : ∀ x y, Lb n' x → Lb n' y → φ' x = φ' y → x = y := by
    have g : ∀ x, Lb n x → φ x = T.turn (φ a) (φ b) → x = c := fun x hx q => by
      rcases H.third with h | h
      · exact F.inj _ _ hx h.1 (q.trans h.2.symm)
      · exact absurd q (h.2 x hx)
    intro x y hx hy q
    rcases (hn x).1 hx with hx | rfl <;> rcases (hn y).1 hy with hy | rfl
    · rw [fo _ hx, fo _ hy] at q; exact F.inj _ _ hx hy q
    · rw [fo _ hx, fc] at q; exact g _ hx q
    · rw [fo _ hy, fc] at q; exact (g _ hy q.symm).symm
    · rfl
  -- open darts
  have b1 : ∀ x, w.o1.testBit x = decide (1 ≤ (od w x).card) := fun x => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, F.o1, od1 D]
  have b2 : ∀ x, w.o2.testBit x = decide (2 ≤ (od w x).card) := fun x => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, F.o2, od2 D]
  have le2 : ∀ x, (od w x).card ≤ 2 := fun x => (od3 D).1 (F.o3 x)
  have on := od_new K V hα hβ
  have dI1 : ∀ x, dI c α β x = true → dD a b c α β x = false ∧ (od w x).card ≤ 1 := fun x q => by
    unfold dI at q
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff] at q
    obtain ⟨rfl, q1, q2⟩ := q
    refine ⟨by unfold dD; rw [q1, q2]; simp, ?_⟩
    by_contra g
    exact hο (by rw [b2]; exact decide_eq_true (by omega)) ⟨q1, q2⟩
  have B := fun x => od_bits (on x) (le2 x) (dI1 x)
  have b1' : ∀ x, w'.o1.testBit x = decide (1 ≤ (od w' x).card) := fun x => by rw [W.o1, b1, b2]; exact (B x).2.1
  have b2' : ∀ x, w'.o2.testBit x = decide (2 ≤ (od w' x).card) := fun x => by rw [W.o2, b1, b2]; exact (B x).2.2
  have dDl : ∀ x, dD a b c α β x = true → Lb n' x := fun x q => by
    unfold dD at q
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff] at q
    rcases q with q | q | q
    · rw [q.1]; exact up K.la
    · rw [q.1]; exact up K.lb
    · rw [q.1.1]; exact lc
  -- a closed label stays closed
  have cl : ∀ x, Lb n x → w.o1.testBit x = false → w'.o1.testBit x = false ∧ dD a b c α β x = false := fun x hx q => by
    rw [b1, decide_eq_false_iff_not] at q
    have i0 : dI c α β x = false := by
      rw [← Bool.not_eq_true]; intro g
      unfold dI at g
      rw [Bool.and_eq_true, decide_eq_true_iff] at g
      obtain ⟨rfl, -⟩ := g
      exact q ((od1 D).1 (cho_open r p F H hx))
    have o := on x
    rw [i0] at o
    rw [b1', decide_eq_false_iff_not]
    cases g : dD a b c α β x
    · rw [g] at o; simp only [Bool.toNat_false] at o; exact ⟨by omega, rfl⟩
    · rw [g] at o; simp only [Bool.toNat_false, Bool.toNat_true] at o; omega
  have nn := nbd_new K V hα hβ hn
  have knb : ∀ x, x ≠ 1 → knw w x = (nbd w n x).card := fun x x1 => by
    by_cases h : Lb n x
    · exact F.kn x h x1
    · rw [F.kz x h, eq_comm, card_eq_zero, eq_empty_iff_forall_notMem]
      exact fun y hy => h (nbd_lb F hy).1
  have l1 : Lb n 1 := ⟨le_rfl, by have := F.n8; omega⟩
  have le7 : ∀ x, x ≠ 1 → (nbd w' n' x).card ≤ 7 := fun x x1 => by
    have m : ∀ {y}, y ∈ nbd w' n' x → Lb n' y ∧ T.edge (φ' x) (φ' y) := fun {y} h => by
      unfold nbd at h; rw [mem_filter, mem_Icc] at h
      exact ⟨h.1, h.2.elim (edge _ _) fun h => r.rev (edge _ _ h)⟩
    by_cases hx : Lb n' x
    swap
    · rw [card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun y hy => ?_)]
      · decide
      · unfold nbd at hy; rw [mem_filter] at hy
        exact hx (hy.2.elim (fun q => (dom _ _ q).1) fun q => (dom _ _ q).2)
    have c7 : (T.nbr (φ' x)).card ≤ 7 := by
      by_contra q
      exact x1 (inj x 1 hx (up l1) ((lone (φ' x) (by omega)).1.trans (fo 1 l1).symm))
    refine le_trans ?_ c7
    rw [← card_image_of_injOn (f := φ') fun y hy z hz q => inj y z (m hy).1 (m hz).1 q]
    refine card_le_card fun v hv => ?_
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hv
    exact mem_nbr.2 (m hy).2
  have kn' : ∀ x, x ≠ 1 → knw w' x = (nbd w' n' x).card := fun x x1 => by
    have a1 := nn x; have a2 := le7 x x1; have a3 := knb x x1
    rw [W.kn x (by omega)]; omega
  refine ⟨φ', n', fo 1 ⟨le_rfl, by have := F.n8; omega⟩, ?_⟩
  exact {
    n8 := n8
    n25 := n25
    u := by
      have c1 := K.c1
      apply Nat.eq_of_testBit_eq; intro x
      rw [W.u, Nat.testBit_or, Bool.eq_iff_iff, Bool.or_eq_true, bit_u F, Nat.testBit_two_pow, decide_eq_true_iff,
        Nat.testBit_two_pow_sub_succ (x := 1) (Nat.one_lt_two_pow (by omega)), eq_comm (a := c), ← hn]
      rcases x with _ | x
      · simp [Lb]
      · simp [Lb, Nat.testBit_succ]
    inj := inj
    dom := dom
    tr := fun x y hy => by
      rw [W.t y x hy.2, F.tr x y hy, V]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro (q | q | q)
        · exact .inr (.inr ⟨q.2, q.1⟩)
        · exact .inl ⟨q.2, q.1⟩
        · exact .inr (.inl ⟨q.2, q.1⟩)
      · rintro (q | q | q)
        · exact .inr (.inl ⟨q.2, q.1⟩)
        · exact .inr (.inr ⟨q.2, q.1⟩)
        · exact .inl ⟨q.2, q.1⟩
    edge := edge
    face := fun x y h => by
      rcases (V x y).1 h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨z, h1, h2, h3⟩ := F.face _ _ h
        exact ⟨z, (V _ _).2 (.inl h1), (V _ _).2 (.inl h2), by rw [fo _ (F.dom _ _ h).1, fo _ (F.dom _ _ h).2, fo _ (F.dom _ _ h2).1]; exact h3⟩
      · exact ⟨c, (V _ _).2 (.inr (.inr (.inl ⟨rfl, rfl⟩))), (V _ _).2 (.inr (.inr (.inr ⟨rfl, rfl⟩))), by rw [fa, fb, fc]⟩
      · exact ⟨a, (V _ _).2 (.inr (.inr (.inr ⟨rfl, rfl⟩))), (V _ _).2 (.inr (.inl ⟨rfl, rfl⟩)), by rw [fa, fb, fc, t3]⟩
      · exact ⟨b, (V _ _).2 (.inr (.inl ⟨rfl, rfl⟩)), (V _ _).2 (.inr (.inr (.inl ⟨rfl, rfl⟩))), by rw [fa, fb, fc, t4]⟩
    touch := fun x h => by
      rcases (hn x).1 h with h | rfl
      · obtain ⟨y, hy⟩ := F.touch x h; exact ⟨y, (V _ _).2 (.inl hy)⟩
      · exact ⟨b, (V _ _).2 (.inr (.inr (.inl ⟨rfl, rfl⟩)))⟩
    o1 := fun x => by rw [b1', decide_eq_true_iff, od1 D']
    o2 := fun x => by rw [b2', decide_eq_true_iff, od2 D']
    o3 := fun x => (od3 D').2 (B x).1
    l2 := fun x h => by
      rw [W.l2] at h; rw [W.l1, W.l0]
      have := F.l2 x h
      exact ⟨up this.1, by rw [fo _ this.1]; exact this.2⟩
    l1 := fun x h => by rw [W.l1] at h; rw [W.l2]; exact F.l1 x h
    l0 := fun x h => by rw [W.l0] at h; rw [W.l2]; exact F.l0 x h
    kn := fun x _ x1 => kn' x x1
    kz := fun x h => by
      rw [kn' x (fun e => h (e ▸ up l1)), card_eq_zero, eq_empty_iff_forall_notMem]
      intro y hy
      unfold nbd at hy; rw [mem_filter] at hy
      exact h (hy.2.elim (fun q => (dom _ _ q).1) fun q => (dom _ _ q).2)
    qq := fun h hh => by
      rw [W.qq, W.l2, W.l1, W.l0, ← F.qq h hh]
      congr 2; ext x
      rw [mem_filter, mem_filter, mem_Icc, mem_Icc]
      exact ⟨fun q => ⟨(F.l2 x q.2.1).1, q.2⟩, fun q => ⟨up q.1, q.2⟩⟩
    qt := by rw [W.qq]; exact F.qt
    p := fun x h => by
      rw [W.p, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | ⟨h1, h2⟩
      · have q := F.p x h; exact ⟨up q.1, (cl x q.1 q.2).1⟩
      · refine ⟨dDl x h1, ?_⟩
        rw [b1', decide_eq_false_iff_not]
        rw [b2, Bool.not_eq_true', decide_eq_false_iff_not] at h2
        have o := on x
        cases i : dI c α β x
        · rw [h1, i] at o; simp only [Bool.toNat_false, Bool.toNat_true] at o; omega
        · have := (dI1 x i).1; rw [h1] at this; cases this
    bf := by rw [W.b0, W.b1]; exact F.bf
    bs := fun j hj => by
      rw [W.b0, W.b1]
      refine (F.bs j hj).trans (Nat.add_le_add_left ?_ _)
      rw [sum_congr (g := fun x => s j (φ' x)) rfl fun x hx => by rw [fo x (mem_Icc.1 (mem_filter.1 hx).1)]]
      refine sum_le_sum_of_subset fun x hx => ?_
      rw [mem_filter, mem_Icc] at hx ⊢
      have q := cl x hx.1 hx.2.1
      exact ⟨up hx.1, q.1, by rw [W.p, hx.2.2, q.2]; rfl⟩
    r1 := by rw [W.p, F.r1, (cl 1 ⟨le_rfl, by have := F.n8; omega⟩ F.ro).2]; rfl
    ro := (cl 1 ⟨le_rfl, by have := F.n8; omega⟩ F.ro).1
    r8 := fun x h1 h2 => by
      have := F.n8
      rw [fo x ⟨by omega, by omega⟩, fo 1 ⟨le_rfl, by omega⟩]; exact F.r8 x h1 h2
    l21 := by rw [W.l2]; exact F.l21 }
/-- the face a → b → c → a is added; `n' = n` or `n' = n + 1` and `φ' (n + 1) = T.turn (φ a) (φ b)` -/
theorem apply_fit (X : Gen.Ctx T σ C0) (lone : Gen.Lone T (φ 1)) (h : Wf k P) (hl : l < 2 ^ k) (hx : ln P.x l = 2 ^ c) (F : Fit T s bud φ n (vw P l)) (H : Cho T φ n (vw P l) a b c) :
    ∃ φ' n', φ' 1 = φ 1 ∧ Fit T s bud φ' n' (vw (apply1 (ones k) P) l) ∧ ln (apply1 (ones k) P).x l = 0 := by
  have W := ap_new h hl H.wa H.wb hx
  obtain ⟨φ', n', h1, h2⟩ := new_fit X lone F H W
  exact ⟨φ', n', h1, h2, W.x⟩
end T25.Lane
