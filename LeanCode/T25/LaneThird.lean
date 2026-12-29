import T25.LaneGeo
/-! The third vertex of the open dart `a → b`: which label it can have, and what a program sees of it (no lanes). -/
namespace T25.Lane
open T25.Hull27 T25.Hull27.Atlas Finset
variable {T : Atlas} {s : ℕ → Label → ℕ} {bud : ℕ → ℕ} {φ : ℕ → Label} {n x y z a b c : ℕ} {w : PL} {σ : Label → ℕ} {C0 : Gen.Cls}

/-- room for `j` more neighbours -/
def Rm (T : Atlas) (φ : ℕ → Label) (n : ℕ) (w : PL) (j x : ℕ) : Prop := (nbd w n x).card + j ≤ (T.nbr (φ x)).card
/-- all neighbours are known -/
def Cl (T : Atlas) (φ : ℕ → Label) (n : ℕ) (w : PL) (x : ℕ) : Prop := (T.nbr (φ x)).card = (nbd w n x).card

theorem opn_edge (r : T.Regular) (F : Fit T s bud φ n w) (h : opn w a b) : T.edge (φ a) (φ b) := r.rev (F.edge _ _ h.1)
theorem opnL (F : Fit T s bud φ n w) (h : opn w a b) : Lb n a ∧ Lb n b := (F.dom _ _ h.1).symm

theorem third_new (r : T.Regular) (p : T.Pure) (F : Fit T s bud φ n w) (h : opn w a b) (hv : ∀ x, Lb n x → φ x ≠ T.turn (φ a) (φ b)) :
    n + 1 ≤ 25 ∧ Rm T φ n w 1 a ∧ Rm T φ n w 1 b := by
  obtain ⟨e1, e2, _, _⟩ := tri_of r p (opn_edge r F h)
  refine ⟨?_, kn_lt r F (r.rev e2) fun y hy => hv y (nbd_lb F hy).2, kn_lt r F e1 fun y hy => hv y (nbd_lb F hy).2⟩
  have i : Set.InjOn φ (Icc 1 n : Finset ℕ) := fun x hx y hy e => F.inj x y (mem_Icc.1 hx) (mem_Icc.1 hy) e
  have := card_le_univ (insert (T.turn (φ a) (φ b)) ((Icc 1 n).image φ))
  rw [card_insert_of_notMem (by rw [mem_image]; rintro ⟨x, hx, e⟩; exact hv x (mem_Icc.1 hx) e), card_image_of_injOn i, Nat.card_Icc] at this
  simpa using this

theorem third_old (r : T.Regular) (p : T.Pure) (F : Fit T s bud φ n w) (h : opn w a b) (hc : Lb n c) (e : φ c = T.turn (φ a) (φ b)) :
    (c ≠ a ∧ c ≠ b ∧ ¬cov w c a ∧ ¬cov w b c ∧ w.o1.testBit c = true) ∧
    (¬cov w a c → Rm T φ n w 1 a ∧ Rm T φ n w 1 c ∧ (∀ z, cov w z a → z ≠ b → ¬cov w z c) ∧ ∀ z, z ∈ nbd w n a → z ≠ b → ¬cov w c z) ∧
    (¬cov w c b → Rm T φ n w 1 b ∧ Rm T φ n w 1 c ∧ (∀ z, z ∈ nbd w n b → z ≠ a → ¬cov w z c) ∧ ∀ z, cov w b z → z ≠ a → ¬cov w c z) ∧
    (¬cov w a c → ¬cov w c b → Rm T φ n w 2 c) ∧
    (cov w a c → w.o2.testBit a = false → Cl T φ n w a) ∧ (cov w c b → w.o2.testBit b = false → Cl T φ n w b) ∧
    (cov w a c → cov w c b → w.o2.testBit c = false → Cl T φ n w c) := by
  obtain ⟨la, lb⟩ := opnL F h
  have ab := opn_edge r F h
  obtain ⟨bc, ca, t1, t2⟩ := tri_of r p ab
  rw [← e] at bc ca t1 t2
  have inj := F.inj
  have nca : ¬cov w c a := fun k => h.2 (face_of F k lb t2.symm).1
  have nbc : ¬cov w b c := fun k => h.2 (face_of F k la t1.symm).2
  have cna : c ≠ a := fun k => r.ne ca (by rw [k])
  have cnb : c ≠ b := fun k => r.ne bc (by rw [k])
  have ma : ¬cov w a c → c ∉ nbd w n a := fun k m => ((mem_nbd F).1 m).elim k nca
  have mb : ¬cov w c b → c ∉ nbd w n b := fun k m => ((mem_nbd F).1 m).elim nbc k
  have ma' : ¬cov w a c → a ∉ nbd w n c := fun k m => ((mem_nbd F).1 m).elim nca k
  have mb' : ¬cov w c b → b ∉ nbd w n c := fun k m => ((mem_nbd F).1 m).elim k nbc
  have ne : ∀ {x y : ℕ}, Lb n y → y ∉ nbd w n x → ∀ z ∈ nbd w n x, φ z ≠ φ y := fun hy m z hz k => m (inj _ _ (nbd_lb F hz).2 hy k ▸ hz)
  have uniq : ∀ {x y : ℕ}, w.o2.testBit x = false → opn w x y → ∀ y', opn w x y' → y' = y := fun {x y} k o y' o' => by
    by_contra q
    have := (F.o2 x).2 ⟨y', y, q, o', o⟩
    rw [k] at this; cases this
  refine ⟨⟨cna, cnb, nca, nbc, ?_⟩, fun k => ⟨kn_lt r F (r.rev ca) (ne hc (ma k)), kn_lt r F ca (ne la (ma' k)), ?_, ?_⟩,
    fun k => ⟨kn_lt r F bc (ne hc (mb k)), kn_lt r F (r.rev bc) (ne lb (mb' k)), ?_, ?_⟩,
    fun k k' => kn_lt2 r F ca (r.rev bc) (r.ne ab) (ne la (ma' k)) (ne lb (mb' k')), fun k o => ?_, fun k o => ?_, fun k k' o => ?_⟩
  · by_contra k
    have o : ∀ y, ¬opn w c y := fun y hy => k ((F.o1 c).2 ⟨y, hy⟩)
    obtain ⟨y, hy, q⟩ := closed_all r p F hc o ca
    have := inj _ _ (nbd_lb F hy).2 la q; subst this
    exact ((mem_nbd F).1 hy).elim nca fun k => o y ⟨k, nca⟩
  · intro z h1 h2 h3
    rcases Gen.clique_turn r (r.rev (F.edge _ _ h1)) (r.rev ca) (F.edge _ _ h3) with q | q
    · exact k (face_of F h1 hc q.symm).1
    · exact h2 (inj _ _ (F.dom _ _ h1).1 lb (by rw [← q, t2]))
  · intro z h1 h2 h3
    have lz := (nbd_lb F h1).2
    have za := r.rev (nbd_edge r F h1)
    rcases Gen.clique_turn r (nbd_edge r F h1) (r.rev ca) (r.rev (F.edge _ _ h3)) with q | q
    · have t := (tri_of r p za).2.2.2
      rw [q] at t
      exact k (face_of F h3 la t.symm).2
    · exact h2 (inj _ _ lz lb (by rw [← q, t2]))
  · intro z h1 h2 h3
    have lz := (nbd_lb F h1).2
    have bz := nbd_edge r F h1
    rcases Gen.clique_turn r bc bz (r.rev (F.edge _ _ h3)) with q | q
    · have t := (tri_of r p (r.rev bc)).2.2.2
      rw [q] at t
      exact k (face_of F h3 lb t.symm).1
    · have t := (tri_of r p (r.rev bz)).2.2.1
      rw [q] at t
      exact h2 (inj _ _ lz la (by rw [← t, t1]))
  · intro z h1 h2 h3
    have lz := (F.dom _ _ h1).2
    have bz := F.edge _ _ h1
    rcases Gen.clique_turn r bc bz (F.edge _ _ h3) with q | q
    · have t := (tri_of r p (r.rev bc)).2.2.1
      rw [q] at t
      exact k (face_of F h1 hc t.symm).2
    · have t := (tri_of r p (r.rev bz)).2.2.1
      rw [q] at t
      exact h2 (inj _ _ lz la (by rw [← t, t1]))
  · exact closing r p F h (uniq o h) ⟨k, nca⟩ t2
  · exact closing r p F ⟨k, nbc⟩ (uniq o ⟨k, nbc⟩) ⟨h.1, h.2⟩ e.symm
  · exact closing r p F ⟨k, nca⟩ (uniq o ⟨k, nca⟩) ⟨k', nbc⟩ t1

/-- an open dart: there is a third vertex, with an old label or the new one -/
theorem third_ex (T : Atlas) (φ : ℕ → Label) (n a b : ℕ) : (∃ c, Lb n c ∧ φ c = T.turn (φ a) (φ b)) ∨ ∀ x, Lb n x → φ x ≠ T.turn (φ a) (φ b) := by
  by_cases h : ∃ c, Lb n c ∧ φ c = T.turn (φ a) (φ b)
  · exact .inl h
  · exact .inr fun x hx e => h ⟨x, hx, e⟩

/-! ## the number of vertices of each degree -/
/-- a label whose degree is not known yet: a vertex of its degree is still to come -/
theorem unk_byte (F : Fit T s bud φ n w) (hx : Lb n x) (hu : w.l2.testBit x = false) {h : ℕ} (hh : h < 4) (d : Gen.deg T (φ x) = 4 + h) :
    1 ≤ w.qq / 2 ^ (8 * h) % 256 := by
  have q := F.qq h hh
  set K := (Icc 1 n).filter fun x => w.l2.testBit x = true ∧ letr w.l1 w.l0 x = h
  have i : Set.InjOn φ K := fun x hx y hy e => F.inj x y (mem_Icc.1 (mem_filter.1 hx).1) (mem_Icc.1 (mem_filter.1 hy).1) e
  have : (insert (φ x) (K.image φ)).card ≤ Gen.num T (4 + h) := card_le_card fun v hv => by
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases mem_insert.1 hv with rfl | hv
    · exact d
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hv
      have := (mem_filter.1 hy).2
      rw [(F.l2 y this.1).2, this.2]
  rw [card_insert_of_notMem, card_image_of_injOn i] at this
  · omega
  · rw [mem_image]; rintro ⟨y, hy, e⟩
    have h1 := (mem_filter.1 hy).2.1
    rw [F.inj y x (mem_Icc.1 (mem_filter.1 hy).1) hx e, hu] at h1; cases h1

/-- no open dart: the state is all of `T` -/
theorem fit_done (X : Gen.Ctx T σ C0) (F : Fit T s bud φ n w) (h : w.o1 = 0) :
    n = 25 ∧ (∀ v, ∃ x, Lb 25 x ∧ φ x = v) ∧ ∀ x y, Lb 25 x → Lb 25 y → (T.edge (φ x) (φ y) ↔ cov w x y) := by
  have r := X.ht.toRegular
  have o : ∀ x y, ¬opn w x y := fun x y k => by have := (F.o1 x).2 ⟨y, k⟩; rw [h, Nat.zero_testBit] at this; cases this
  have sup (v : Label) : v ∈ support (relation T) := by rw [relation_support r]; exact mem_univ _
  have l1 : Lb n 1 := ⟨le_rfl, by have := F.n8; omega⟩
  have all : ∀ v, ∃ x, Lb n x ∧ φ x = v := fun v =>
    X.conn (fun v => ∃ x, Lb n x ∧ φ x = v) (fun i j _ _ e ⟨x, hx, q⟩ => by
      subst q
      obtain ⟨y, hy, q⟩ := closed_all r X.pure F hx (o x) (relation_edge.1 e)
      exact ⟨y, (nbd_lb F hy).2, q⟩) (φ 1) (sup _) ⟨1, l1, rfl⟩ v (sup v)
  have n25 : n = 25 := by
    refine le_antisymm F.n25 ?_
    have : (univ : Finset Label) ⊆ (Icc 1 n).image φ := fun v _ => by
      obtain ⟨x, hx, e⟩ := all v
      exact mem_image.2 ⟨x, mem_Icc.2 hx, e⟩
    have := (card_le_card this).trans card_image_le
    rw [Nat.card_Icc] at this
    simpa using this
  subst n25
  refine ⟨rfl, all, fun x y hx hy => ⟨fun e => ?_, F.edge x y⟩⟩
  obtain ⟨z, hz, q⟩ := closed_all r X.pure F hx (o x) e
  have := F.inj _ _ (nbd_lb F hz).2 hy q; subst this
  exact ((mem_nbd F).1 hz).elim id fun k => (no_open r X.pure F (o x)).2 k
theorem fit_all (X : Gen.Ctx T σ C0) (F : Fit T s bud φ n w) (h : w.o1 = 0) : n = 25 := (fit_done X F h).1
end T25.Lane
