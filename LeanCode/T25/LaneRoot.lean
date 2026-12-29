import T25.LaneRootK
import T25.LanePrice
import T25.GenWUnit
/-! The first state of a root (`rootB`, T25/LaneRootK.lean): label 1 = a vertex `v0` of degree 7, labels 2 .. 8 = its neighbours in cyclic order.
`root_fit`: it is a part of every triangulation that has a vertex with the degrees `rt` around it. `root_ex`, `root_wf`: the start of the search. -/
namespace T25.Lane
open T25.Hull27 T25.Hull27.Atlas T25.Gen Finset
variable {T : Atlas} {σ : ℕ → Label → ℕ} {v0 u : Label} {W : GenW.Cls} {N rt : List ℕ} {S w : PL}

/-- the first state, as facts about its words -/
structure RootW (W : GenW.Cls) (N rt : List ℕ) (w : PL) : Prop where
  q : ∀ x, x < 26 → w.q x = rowQ.getD x 0
  t : ∀ x, x < 26 → w.t x = rowT.getD x 0
  o1 : w.o1 = 508
  o2 : w.o2 = 0
  l2 : w.l2 = 510
  u : w.u = 510
  k2 : w.k2 = 2
  k1 : w.k1 = 510
  k0 : w.k0 = 510
  p : w.p = 0
  x : w.x = 0
  l1 : Nat.land w.l1 510 = w.l1
  l0 : Nat.land w.l0 510 = w.l0
  d1 : letr w.l1 w.l0 1 = 3
  dn : ∀ i, i < rt.length → 4 + letr w.l1 w.l0 (i + 2) = rt.getD i 0
  qt : w.qq < 2 ^ 32
  qq : ∀ h, h < 4 → w.qq / 2 ^ (8 * h) % 256 + cn8 w.l1 w.l0 h = N.getD h 0
  b0 : w.b0 % 65536 < 32768 ∧ budOf W 0 ≤ 2 * (w.b0 % 65536) + 1 + t0V W rt 0
  b1 : w.b0 / 65536 < 32768 ∧ budOf W 1 ≤ 2 * (w.b0 / 65536) + 1 + t0V W rt 1
  b2 : w.b1 < 32768 ∧ budOf W 2 ≤ 2 * w.b1 + 1 + t0V W rt 2

/-! ## seven faces around the label 1 -/
def rnx (i : ℕ) : ℕ := (i + 1) % 7 + 2
def rc0 (x y : ℕ) : Bool := (rowQ.getD x 0).testBit y
theorem rc0_lb {x y : ℕ} (h : rc0 x y = true) : Lb 8 x ∧ Lb 8 y := by
  have x26 : x < 26 := by
    by_contra c
    unfold rc0 at h; rw [List.getD_eq_default _ _ (by simp only [rowQ, List.length]; omega), Nat.zero_testBit] at h; cases h
  have r : ∀ x < 26, rowQ.getD x 0 < 2 ^ 9 := by decide
  have y9 : y < 9 := by
    by_contra c
    unfold rc0 at h; rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (r x x26) (Nat.pow_le_pow_right (by decide) (not_lt.1 c)))] at h; cases h
  have d : ∀ x < 26, ∀ y < 9, rc0 x y = true → Lb 8 x ∧ Lb 8 y := by decide +kernel
  exact d x x26 y y9 h
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem rc0_cases {x y : ℕ} (h : rc0 x y = true) : ∃ i, i < 7 ∧ ((x = 1 ∧ y = rnx i) ∨ (x = i + 2 ∧ y = 1) ∨ (x = rnx i ∧ y = i + 2)) := by
  obtain ⟨a, b⟩ := rc0_lb h
  have d : ∀ x < 9, ∀ y < 9, rc0 x y = true → ∃ i, i < 7 ∧ ((x = 1 ∧ y = rnx i) ∨ (x = i + 2 ∧ y = 1) ∨ (x = rnx i ∧ y = i + 2)) := by decide +kernel
  exact d x (Nat.lt_succ_of_le a.2) y (Nat.lt_succ_of_le b.2) h
theorem rc0_wheel : ∀ i < 7, rc0 1 (rnx i) = true ∧ rc0 (i + 2) 1 = true ∧ rc0 (rnx i) (i + 2) = true := by decide +kernel

theorem RootW.cov (R : RootW W N rt w) (x y : ℕ) : cov w x y ↔ rc0 x y = true := by
  constructor
  · rintro ⟨h, k⟩; rwa [R.q x (by omega)] at k
  · intro h
    have l := (rc0_lb h).1
    exact ⟨⟨l.1, l.2.trans (by decide)⟩, by rw [R.q x (by have := l.2; omega)]; exact h⟩

/-- the names of the first eight labels -/
def rphi (T : Atlas) (v0 u : Label) (x : ℕ) : Label := if x = 1 then v0 else T.ringAt v0 u (x - 2)
theorem rphi_two (T : Atlas) (v0 u : Label) (i : ℕ) : rphi T v0 u (i + 2) = T.ringAt v0 u i := by unfold rphi; rw [if_neg (by omega)]; rfl
theorem rphi_nx (r : T.Regular) (e : T.edge v0 u) (h7 : (T.nbr v0).card = 7) (i : ℕ) : rphi T v0 u (rnx i) = T.turn (T.ringAt v0 u i) v0 := by
  rw [← ringAt_succ, ← Cls.ring_mod r e (i + 1), h7]; exact rphi_two T v0 u _

theorem bit510 (x : ℕ) : (510 : ℕ).testBit x = decide (Lb 8 x) := bit_labels 8 x

theorem wheel (r : T.Regular) (pure : T.Pure) (e : T.edge v0 u) (h7 : (T.nbr v0).card = 7) (i : ℕ) :
    T.edge v0 (rphi T v0 u (i + 2)) ∧ T.edge v0 (rphi T v0 u (rnx i)) ∧ T.edge (rphi T v0 u (rnx i)) (rphi T v0 u (i + 2)) ∧
      T.turn (rphi T v0 u (i + 2)) v0 = rphi T v0 u (rnx i) ∧ T.turn v0 (rphi T v0 u (rnx i)) = rphi T v0 u (i + 2) ∧ T.turn (rphi T v0 u (rnx i)) (rphi T v0 u (i + 2)) = v0 := by
  have a := ringAt_edge r e i
  rw [rphi_two, rphi_nx r e h7]
  obtain ⟨t1, t2, t3, t4⟩ := tri_of r pure (r.rev a)
  exact ⟨a, t1, t2, rfl, t3, t4⟩

theorem rphi_inj (r : T.Regular) (e : T.edge v0 u) (h7 : (T.nbr v0).card = 7) {x y : ℕ} (hx : Lb 8 x) (hy : Lb 8 y) (q : rphi T v0 u x = rphi T v0 u y) : x = y := by
  have ne : ∀ i, T.ringAt v0 u i ≠ v0 := fun i h => r.ne (ringAt_edge r e i) h.symm
  by_cases a : x = 1 <;> by_cases b : y = 1
  · rw [a, b]
  · unfold rphi at q; rw [if_pos a, if_neg b] at q; exact absurd q.symm (ne _)
  · unfold rphi at q; rw [if_neg a, if_pos b] at q; exact absurd q (ne _)
  · unfold rphi at q; rw [if_neg a, if_neg b] at q
    unfold Lb at hx hy
    have := ringAt_injOn r e (by rw [h7]; simp; omega) (by rw [h7]; simp; omega) q
    omega

theorem cn8_card (l1 l0 h : ℕ) : ((Icc 1 8).filter fun x => letr l1 l0 x = h).card = cn8 l1 l0 h := by
  have b : ∀ x, (Nat.beq (dgr l1 l0 x) h).toNat = if letr l1 l0 x = h then 1 else 0 := fun x => by
    show (Nat.beq (letr l1 l0 x) h).toNat = _
    by_cases c : letr l1 l0 x = h
    · rw [if_pos c, c, show Nat.beq h h = true from Nat.beq_refl h]; rfl
    · rw [if_neg c, show Nat.beq (letr l1 l0 x) h = false from Bool.eq_false_of_not_eq_true fun q => c (Nat.eq_of_beq_eq_true q)]; rfl
  unfold cn8
  rw [card_filter, show Icc 1 8 = ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ) by decide]
  simp only [b]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  omega

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **the first state is a part of `T`** -/
theorem RootW.fit (R : RootW W N rt w) (r : T.Regular) (pure : T.Pure) (cap : Gen.Cap T) (K : GenW.Slk T σ v0 W) (hN : ∀ k, 4 ≤ k → k ≤ 7 → Gen.num T k = Gen.cn N k)
    (e : T.edge v0 u) (hw : T.word v0 u = rt) : Fit T σ (budOf W) (rphi T v0 u) 8 w := by
  have h7 : (T.nbr v0).card = 7 := by rw [← cap.deg]; exact K.d0
  have C := R.cov
  have wh := wheel r pure e h7
  have op : ∀ {x y}, opn w x y → x ≠ 1 ∧ Lb 8 x ∧ y = (if x = 8 then 2 else x + 1) := fun {x y} h => by
    obtain ⟨a, b⟩ := h
    rw [C] at a b
    obtain ⟨la, lb⟩ := rc0_lb a
    have d : ∀ x < 9, ∀ y < 9, rc0 y x = true → ¬rc0 x y = true → x ≠ 1 ∧ y = (if x = 8 then 2 else x + 1) := by decide +kernel
    have := d x (Nat.lt_succ_of_le lb.2) y (Nat.lt_succ_of_le la.2) a b
    exact ⟨this.1, lb, this.2⟩
  have op' : ∀ x, Lb 8 x → x ≠ 1 → opn w x (if x = 8 then 2 else x + 1) := fun x h h1 => by
    have d : ∀ x < 9, 1 ≤ x → x ≠ 1 → rc0 (if x = 8 then 2 else x + 1) x = true ∧ ¬rc0 x (if x = 8 then 2 else x + 1) = true := by decide +kernel
    have := d x (Nat.lt_succ_of_le h.2) h.1 h1
    exact ⟨(C _ _).2 this.1, fun q => this.2 ((C _ _).1 q)⟩
  have len : rt.length = 7 := by rw [← hw, word_length cap, K.d0]
  refine ⟨le_rfl, by decide, R.u, fun x y hx hy q => rphi_inj r e h7 hx hy q, fun x y h => rc0_lb ((C x y).1 h), fun x y hy => ?_, fun x y h => ?_, fun x y h => ?_, fun x hx => ?_, fun x => ?_, fun x => ?_,
    fun x y z t h1 h2 _ => ?_, fun x h => ?_, fun x h => ?_, fun x h => ?_, fun x h _ => ?_, fun x h => ?_, fun h hh => ?_, R.qt, fun x h => ?_, ⟨R.b0.1, R.b1.1, R.b2.1⟩, fun j hj => ?_, ?_, ?_, fun x h2 h8 => ?_, by rw [R.l2]; decide⟩
  · -- columns
    rw [C, R.t y (by have := hy.2; omega)]
    by_cases x9 : x < 9
    · have d : ∀ y < 26, ∀ x < 9, 1 ≤ y → ((rowT.getD y 0).testBit x = true ↔ rc0 x y = true) := by decide +kernel
      exact d y (by have := hy.2; omega) x x9 hy.1
    · constructor
      · intro h
        have d : ∀ y < 26, rowT.getD y 0 < 2 ^ 9 := by decide
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (d y (by have := hy.2; omega)) (Nat.pow_le_pow_right (by decide) (not_lt.1 x9)))] at h; cases h
      · intro h; have := (rc0_lb h).1.2; omega
  · -- edges
    obtain ⟨i, _, h | h | h⟩ := rc0_cases ((C x y).1 h) <;> rw [h.1, h.2]
    · exact (wh i).2.1
    · exact r.rev (wh i).1
    · exact (wh i).2.2.1
  · -- faces
    obtain ⟨i, hi, h | h | h⟩ := rc0_cases ((C x y).1 h) <;> rw [h.1, h.2]
    · exact ⟨i + 2, (C _ _).2 (rc0_wheel i hi).2.2, (C _ _).2 (rc0_wheel i hi).2.1, (wh i).2.2.2.2.1⟩
    · exact ⟨rnx i, (C _ _).2 (rc0_wheel i hi).1, (C _ _).2 (rc0_wheel i hi).2.2, (wh i).2.2.2.1⟩
    · exact ⟨1, (C _ _).2 (rc0_wheel i hi).2.1, (C _ _).2 (rc0_wheel i hi).1, (wh i).2.2.2.2.2⟩
  · have d : ∀ x < 9, 1 ≤ x → ∃ y < 9, rc0 y x = true := by decide +kernel
    obtain ⟨y, _, h⟩ := d x (Nat.lt_succ_of_le hx.2) hx.1
    exact ⟨y, (C _ _).2 h⟩
  · rw [R.o1]
    have q : (508 : ℕ).testBit x = true ↔ Lb 8 x ∧ x ≠ 1 := by
      by_cases x9 : x < 9
      · have d : ∀ x < 9, ((508 : ℕ).testBit x = true ↔ Lb 8 x ∧ x ≠ 1) := by decide +kernel
        exact d x x9
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 508 < 2 ^ 9) (Nat.pow_le_pow_right (by decide) (not_lt.1 x9)))]
        exact ⟨fun h => (by cases h), fun h => absurd (Nat.lt_succ_of_le h.1.2) x9⟩
    rw [q]
    exact ⟨fun h => ⟨_, op' x h.1 h.2⟩, fun ⟨y, h⟩ => ⟨(op h).2.1, (op h).1⟩⟩
  · rw [R.o2, Nat.zero_testBit]
    exact ⟨fun h => (by cases h), fun ⟨y, z, ne, h1, h2⟩ => absurd ((op h1).2.2.trans (op h2).2.2.symm) ne⟩
  · exact .inl ((op h1).2.2.trans (op h2).2.2.symm)
  · rw [R.l2, bit510] at h
    have h := of_decide_eq_true h
    refine ⟨h, ?_⟩
    rw [cap.deg]
    by_cases c : x = 1
    · rw [c, R.d1]; unfold rphi; rw [if_pos rfl, h7]
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ x by have := h.1; omega)
      have hi : i < rt.length := by have := h.2; omega
      rw [rphi_two, R.dn i hi]
      have hi' : i < (T.word v0 u).length := by rw [hw]; exact hi
      rw [← hw, List.getD_eq_getElem _ _ hi']; simp [Atlas.word]
  · rw [← R.l1] at h; rw [R.l2]
    have := Nat.testBit_and w.l1 510 x
    exact (Bool.and_eq_true_iff.1 (this.symm.trans h)).2
  · rw [← R.l0] at h; rw [R.l2]
    have := Nat.testBit_and w.l0 510 x
    exact (Bool.and_eq_true_iff.1 (this.symm.trans h)).2
  · have d : ∀ x < 9, 1 ≤ x → 4 * ((2 : ℕ).testBit x).toNat + 2 * ((510 : ℕ).testBit x).toNat + ((510 : ℕ).testBit x).toNat = ((Icc 1 8).filter fun y => rc0 x y = true ∨ rc0 y x = true).card := by decide +kernel
    unfold knw nbd
    rw [R.k2, R.k1, R.k0, d x (Nat.lt_succ_of_le h.2) h.1]
    exact congrArg card (filter_congr fun y _ => by rw [C, C])
  · unfold knw
    rw [R.k2, R.k1, R.k0, bit510, decide_eq_false h]
    have : (2 : ℕ).testBit x = false := by
      rw [← Bool.not_eq_true]; intro q
      have := bit510 x
      rw [decide_eq_false h] at this
      rcases Nat.lt_or_ge x 9 with c | c
      · have d : ∀ x < 9, (2 : ℕ).testBit x = true → (510 : ℕ).testBit x = true := by decide
        rw [d x c q] at this; cases this
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 2 < 2 ^ 9) (Nat.pow_le_pow_right (by decide) c))] at q; cases q
    rw [this]; rfl
  · have q := hN (4 + h) (by omega) (by omega)
    rw [q]; unfold Gen.cn
    rw [show 4 + h - 4 = h by omega, ← R.qq h hh, ← cn8_card]
    refine congrArg (fun z => w.qq / 2 ^ (8 * h) % 256 + z) (congrArg card (filter_congr fun x hx => ?_))
    rw [R.l2, bit510, decide_eq_true (show Lb 8 x from mem_Icc.1 hx)]; simp
  · rw [R.p, Nat.zero_testBit] at h; cases h
  · -- budgets
    have s1 : ((Icc 1 8).filter fun x => w.o1.testBit x = false ∧ w.p.testBit x = false) = {1} := by rw [R.o1, R.p]; decide +kernel
    have t0 : t0V W rt j ≤ σ j v0 := by
      have := K.le0 j (by omega) u e
      rw [← K.d0, letters_word cap v0 u, hw] at this
      rw [K.d0] at this; exact this
    rw [s1, sum_singleton, show rphi T v0 u 1 = v0 from if_pos rfl]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · rw [if_pos rfl]; exact R.b0.2.trans (Nat.add_le_add_left t0 _)
    · rw [if_neg (by decide), if_pos rfl]; exact R.b1.2.trans (Nat.add_le_add_left t0 _)
    · rw [if_neg (by decide), if_neg (by decide)]; exact R.b2.2.trans (Nat.add_le_add_left t0 _)
  · rw [R.p, Nat.zero_testBit]
  · rw [R.o1]; decide
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h2
    rw [show rphi T v0 u 1 = v0 from if_pos rfl]; exact r.rev (wh i).1

/-! ## the check -/
theorem eqR_ok {f : ℕ → ℕ} : ∀ {l : List ℕ} {i : ℕ}, eqR f l i = true → ∀ j < l.length, f (i + j) = l.getD j 0
  | [], _, _, j, h => absurd h (Nat.not_lt_zero j)
  | a :: l, i, h, j, hj => by
    have h : (Nat.beq (f i) a && eqR f l (Nat.succ i)) = true := h
    rw [Bool.and_eq_true] at h
    cases j with
    | zero => exact Nat.eq_of_beq_eq_true h.1
    | succ j =>
      have := eqR_ok h.2 j (Nat.lt_of_succ_lt_succ hj)
      rw [Nat.succ_add_eq_add_succ] at this; exact this

theorem ln_small {X : ℕ} (h : X < 2 ^ 31) (l : ℕ) : ln X l = if l = 0 then X else 0 := by
  unfold ln
  split
  · rename_i c; rw [c, Nat.mul_zero, Nat.shiftRight_zero]; exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))]

structure RootS (W : GenW.Cls) (N rt : List ℕ) (S : PL) : Prop where
  w : RootW W N rt S
  q : ∀ x, x < 26 → S.q x < 2 ^ 31
  t : ∀ x, x < 26 → S.t x < 2 ^ 31
  qq : S.qq < 2 ^ 31
  a : S.a = 0
  b : S.b = 0
  na : S.na = 0
  nb : S.nb = 0

theorem rootB_ok (h : rootB W N rt S = true) : RootS W N rt S := by
  simp only [rootB, budB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hq, ht⟩, ⟨o1, o2⟩, l2, u⟩, ⟨⟨⟨k2, k1⟩, k0, p⟩, ⟨a, b⟩, ⟨na, nb⟩, x⟩, ⟨⟨l1, l0⟩, d1, dn⟩, ⟨qt, ⟨q0, q1⟩, q2, q3⟩, ⟨b0, b0'⟩, ⟨b1, b1'⟩, b2, b2'⟩ := h
  have e : ∀ {a b : ℕ}, Nat.beq a b = true → a = b := fun h => Nat.eq_of_beq_eq_true h
  have le : ∀ {a b : ℕ}, Nat.ble a b = true → a ≤ b := fun h => Nat.le_of_ble_eq_true h
  have Q : ∀ x, x < 26 → S.q x = rowQ.getD x 0 := fun x hx => by have := eqR_ok hq x hx; rwa [Nat.zero_add] at this
  have T : ∀ x, x < 26 → S.t x = rowT.getD x 0 := fun x hx => by have := eqR_ok ht x hx; rwa [Nat.zero_add] at this
  have qt := le qt
  refine ⟨⟨Q, T, e o1, e o2, e l2, e u, e k2, e k1, e k0, e p, e x, e l1, e l0, e d1, fun i hi => ?_, by omega, fun h hh => ?_, ⟨le b0, le b0'⟩, ⟨le b1, le b1'⟩, ⟨le b2, le b2'⟩⟩, fun x hx => ?_, fun x hx => ?_, by omega, e a, e b, e na, e nb⟩
  · have := eqR_ok dn i hi; rw [Nat.add_comm 2 i] at this; exact this
  · rcases (by omega : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3) with rfl | rfl | rfl | rfl
    · have := e q0; rw [← this]; norm_num
    · exact e q1
    · exact e q2
    · exact e q3
  · rw [Q x hx]; exact (by decide : ∀ x < 26, rowQ.getD x 0 < 2 ^ 31) x hx
  · rw [T x hx]; exact (by decide : ∀ x < 26, rowT.getD x 0 < 2 ^ 31) x hx

theorem RootS.all (R : RootS W N rt S) (hz : ∀ i, 25 < i → S.q i = 0 ∧ S.t i = 0) : S.All (· < 2 ^ 31) := by
  have w := R.w
  have l1 : S.l1 < 2 ^ 31 := by rw [← w.l1]; exact lt_of_le_of_lt Nat.and_le_right (by decide)
  have l0 : S.l0 < 2 ^ 31 := by rw [← w.l0]; exact lt_of_le_of_lt Nat.and_le_right (by decide)
  have b0 := w.b0.1; have b1 := w.b1.1; have b2 := w.b2.1
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_, ?_, l1, l0, ?_, ?_, ?_, R.qq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases c : i < 26
    · exact R.q i c
    · rw [(hz i (by omega)).1]; decide
  · by_cases c : i < 26
    · exact R.t i c
    · rw [(hz i (by omega)).2]; decide
  · rw [w.o1]; decide
  · rw [w.o2]; decide
  · rw [w.l2]; decide
  · rw [w.k2]; decide
  · rw [w.k1]; decide
  · rw [w.k0]; decide
  · rw [w.u]; decide
  · rw [w.p]; decide
  · show S.b0 < 2 ^ 31; omega
  · show S.b1 < 2 ^ 31; omega
  · rw [R.a]; decide
  · rw [R.b]; decide
  · rw [R.na]; decide
  · rw [R.nb]; decide
  · rw [w.x]; decide

/-- **the first state is a pool of every width with one lane in use** -/
theorem root_wf (h : rootB W N rt S = true) (hz : ∀ i, 25 < i → S.q i = 0 ∧ S.t i = 0) (k : ℕ) : Wf k S := by
  have R := rootB_ok h
  have A := all_iff.1 (R.all hz)
  refine ⟨all_iff.2 fun i => ?_, all_iff.2 fun i l => ?_, fun l hl => all_iff.2 fun i => ?_⟩
  · exact lt_of_lt_of_le (A i) (Nat.pow_le_pow_right (by decide) (by have := Nat.two_pow_pos k; omega))
  · rw [ln_small (A i)]; split
    · exact A i
    · decide
  · rw [R.w.u, ln_small (by decide)] at hl
    unfold vw
    rw [get_map, ln_small (A i)]
    split
    · rename_i c; rw [if_pos c] at hl; exact absurd hl (by decide)
    · rfl

theorem vw_zero (h : S.All (· < 2 ^ 31)) : vw S 0 = S := get_ext fun i => by
  unfold vw; rw [get_map, ln_small (all_iff.1 h i), if_pos rfl]

variable (r : T.Regular) (pure : T.Pure) (cap : Gen.Cap T) (K : GenW.Slk T σ v0 W) (hN : ∀ k, 4 ≤ k → k ≤ 7 → Gen.num T k = Gen.cn N k) (H : GenW.Has T v0 rt)
include r pure cap K hN H

/-- **the first state of the root `rt` is a part of every `T` with that root** -/
theorem root_fit (h : rootB W N rt S = true) (hz : ∀ i, 25 < i → S.q i = 0 ∧ S.t i = 0) : ∃ φ, φ 1 = v0 ∧ Fit T σ (budOf W) φ 8 (vw S 0) ∧ (vw S 0).x = 0 := by
  have R := rootB_ok h
  obtain ⟨u, e, hw⟩ := H
  rw [vw_zero (R.all hz)]
  exact ⟨rphi T v0 u, if_pos rfl, R.w.fit r pure cap K hN e hw, R.w.x⟩

theorem root_ex (h : rootB W N rt S = true) (hz : ∀ i, 25 < i → S.q i = 0 ∧ S.t i = 0) : Ex (Liv T σ (budOf W) v0) S := by
  obtain ⟨φ, h1, F, hx⟩ := root_fit r pure cap K hN H h hz
  have hu : ln S.u 0 = 510 := F.u
  exact ⟨0, by rw [hu]; decide, .inl ⟨hx, φ, 8, h1, F, .inl hx⟩⟩
end T25.Lane
