import T25.LaneFit
import T25.GenStar
/-! The third vertex of an open dart of a state (no lanes): which labels it can have, what it does to the degrees, which edges are impossible
because every triangle of `T` is a face. -/
namespace T25.Lane
open T25.Hull27 T25.Hull27.Atlas Finset
variable {T : Atlas} {s : ℕ → Label → ℕ} {bud : ℕ → ℕ} {φ : ℕ → Label} {n x y z a b c : ℕ} {w : PL} {σ : Label → ℕ} {C0 : Gen.Cls}

/-- the third vertex of a dart, and the two other darts of its face -/
theorem tri_of (_r : T.Regular) (p : T.Pure) {u v : Label} (e : T.edge u v) :
    T.edge v (T.turn u v) ∧ T.edge (T.turn u v) u ∧ T.turn v (T.turn u v) = u ∧ T.turn (T.turn u v) u = v := by
  obtain ⟨y, t⟩ := p u v e
  rw [t.a.next]
  exact ⟨t.b.edge, t.c.edge, t.b.next, t.c.next⟩

theorem mem_nbd (F : Fit T s bud φ n w) : y ∈ nbd w n x ↔ cov w x y ∨ cov w y x := by
  unfold nbd
  rw [mem_filter, mem_Icc]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases h with h | h
  · exact (F.dom _ _ h).2
  · exact (F.dom _ _ h).1

theorem nbd_lb (F : Fit T s bud φ n w) (h : y ∈ nbd w n x) : Lb n x ∧ Lb n y := by
  rcases (mem_nbd F).1 h with h | h
  · exact F.dom _ _ h
  · exact (F.dom _ _ h).symm

theorem nbd_edge (r : T.Regular) (F : Fit T s bud φ n w) (h : y ∈ nbd w n x) : T.edge (φ x) (φ y) := by
  rcases (mem_nbd F).1 h with h | h
  · exact F.edge _ _ h
  · exact r.rev (F.edge _ _ h)

/-- the face of a closed dart, with the labels known -/
theorem face_of (F : Fit T s bud φ n w) (h : cov w x y) (hz : Lb n z) (e : φ z = T.turn (φ x) (φ y)) : cov w y z ∧ cov w z x := by
  obtain ⟨t, h1, h2, h3⟩ := F.face _ _ h
  have : t = z := F.inj _ _ (F.dom _ _ h1).2 hz (by rw [← h3, e])
  exact this ▸ ⟨h1, h2⟩

/-- a neighbour that has no label or is not known yet -/
theorem kn_lt (r : T.Regular) (F : Fit T s bud φ n w) {v : Label} (e : T.edge (φ x) v) (hv : ∀ y ∈ nbd w n x, φ y ≠ v) :
    (nbd w n x).card + 1 ≤ (T.nbr (φ x)).card := by
  have i : Set.InjOn φ (nbd w n x) := fun y h z k e => F.inj _ _ (nbd_lb F h).2 (nbd_lb F k).2 e
  rw [← card_image_of_injOn i, ← card_insert_of_notMem (a := v) (by rw [mem_image]; rintro ⟨y, h, e⟩; exact hv y h e)]
  refine card_le_card fun u hu => ?_
  rcases mem_insert.1 hu with rfl | hu
  · exact mem_nbr.2 e
  · obtain ⟨y, h, rfl⟩ := mem_image.1 hu; exact mem_nbr.2 (nbd_edge r F h)

theorem kn_lt2 (r : T.Regular) (F : Fit T s bud φ n w) {v v' : Label} (e : T.edge (φ x) v) (e' : T.edge (φ x) v') (ne : v ≠ v')
    (hv : ∀ y ∈ nbd w n x, φ y ≠ v) (hv' : ∀ y ∈ nbd w n x, φ y ≠ v') : (nbd w n x).card + 2 ≤ (T.nbr (φ x)).card := by
  have i : Set.InjOn φ (nbd w n x) := fun y h z k e => F.inj _ _ (nbd_lb F h).2 (nbd_lb F k).2 e
  rw [← card_image_of_injOn i, show ∀ m, m + 2 = m + 1 + 1 from fun _ => rfl,
    ← card_insert_of_notMem (a := v) (by rw [mem_image]; rintro ⟨y, h, e⟩; exact hv y h e),
    ← card_insert_of_notMem (a := v') (by rw [mem_insert, mem_image]; rintro (h | ⟨y, h, e⟩); exact ne h.symm; exact hv' y h e)]
  refine card_le_card fun u hu => ?_
  rcases mem_insert.1 hu with rfl | hu
  · exact mem_nbr.2 e'
  rcases mem_insert.1 hu with rfl | hu
  · exact mem_nbr.2 e
  · obtain ⟨y, h, rfl⟩ := mem_image.1 hu; exact mem_nbr.2 (nbd_edge r F h)

/-- all labels but the root have at most 7 neighbours -/
theorem Fit.low (F : Fit T s bud φ n w) (lone : Gen.Lone T (φ 1)) (hx : Lb n x) (h1 : x ≠ 1) : (T.nbr (φ x)).card ≤ 7 := by
  by_contra q
  exact h1 (F.inj x 1 hx ⟨le_rfl, le_trans (by decide) F.n8⟩ (lone (φ x) (by omega)).1)
theorem Fit.dg (F : Fit T s bud φ n w) (lone : Gen.Lone T (φ 1)) (hx : Lb n x) (h1 : x ≠ 1) : Gen.deg T (φ x) = (T.nbr (φ x)).card := Gen.deg_low (F.low lone hx h1)
theorem kn_le (r : T.Regular) (F : Fit T s bud φ n w) : (nbd w n x).card ≤ (T.nbr (φ x)).card := by
  have i : Set.InjOn φ (nbd w n x) := fun y h z k e => F.inj _ _ (nbd_lb F h).2 (nbd_lb F k).2 e
  rw [← card_image_of_injOn i]
  refine card_le_card fun u hu => ?_
  obtain ⟨y, h, rfl⟩ := mem_image.1 hu; exact mem_nbr.2 (nbd_edge r F h)

/-! ## closed darts into and out of a vertex -/
def ins (w : PL) (n x : ℕ) : Finset ℕ := (Icc 1 n).filter fun y => cov w y x
def outs (w : PL) (n x : ℕ) : Finset ℕ := (Icc 1 n).filter fun y => cov w x y
theorem mem_ins (F : Fit T s bud φ n w) : y ∈ ins w n x ↔ cov w y x := by
  unfold ins; rw [mem_filter, mem_Icc]; exact ⟨fun h => h.2, fun h => ⟨(F.dom _ _ h).1, h⟩⟩
theorem mem_outs (F : Fit T s bud φ n w) : y ∈ outs w n x ↔ cov w x y := by
  unfold outs; rw [mem_filter, mem_Icc]; exact ⟨fun h => h.2, fun h => ⟨(F.dom _ _ h).2, h⟩⟩

theorem in_eq_out (r : T.Regular) (p : T.Pure) (F : Fit T s bud φ n w) : (ins w n x).card = (outs w n x).card := by
  apply le_antisymm
  · choose! f h1 h2 h3 using fun y (h : cov w y x) => F.face _ _ h
    refine card_le_card_of_injOn f (fun y h => (mem_outs F).2 (h1 y ((mem_ins F).1 h))) fun y h z k e => ?_
    have h := (mem_ins F).1 h; have k := (mem_ins F).1 k
    refine F.inj _ _ (F.dom _ _ h).1 (F.dom _ _ k).1 ?_
    have t := (tri_of r p (F.edge _ _ h)).2.2.1
    have t' := (tri_of r p (F.edge _ _ k)).2.2.1
    rw [← t, ← t', h3 y h, h3 z k, e]
  · choose! f h1 h2 h3 using fun y (h : cov w x y) => F.face _ _ h
    refine card_le_card_of_injOn f (fun y h => (mem_ins F).2 (h2 y ((mem_outs F).1 h))) fun y h z k e => ?_
    have h := (mem_outs F).1 h; have k := (mem_outs F).1 k
    refine F.inj _ _ (F.dom _ _ h).2 (F.dom _ _ k).2 ?_
    have t := (tri_of r p (F.edge _ _ h)).2.2.2
    have t' := (tri_of r p (F.edge _ _ k)).2.2.2
    rw [← t, ← t', h3 y h, h3 z k, e]

/-- without an open dart every known dart is closed on both sides -/
theorem no_open (r : T.Regular) (p : T.Pure) (F : Fit T s bud φ n w) (h : ∀ y, ¬opn w x y) : cov w x y ↔ cov w y x := by
  have sub : ins w n x ⊆ outs w n x := fun y hy => (mem_outs F).2 (by
    by_contra k; exact h y ⟨(mem_ins F).1 hy, k⟩)
  have e := eq_of_subset_of_card_le sub (in_eq_out r p F).ge
  rw [← mem_outs F, ← mem_ins F, e]

/-- one open dart `x → y`: then there is one dart into `x` that is not closed -/
theorem one_open (r : T.Regular) (p : T.Pure) (F : Fit T s bud φ n w) (o : ∀ y', opn w x y' → y' = y) (_h : opn w x y) {z z' : ℕ}
    (h1 : cov w x z ∧ ¬cov w z x) (h2 : cov w x z' ∧ ¬cov w z' x) : z = z' := by
  have e := in_eq_out (x := x) r p F
  have c1 : (ins w n x \ outs w n x).card = (outs w n x \ ins w n x).card := by
    have a1 := card_sdiff_add_card_inter (ins w n x) (outs w n x)
    have a2 := card_sdiff_add_card_inter (outs w n x) (ins w n x)
    rw [inter_comm] at a2; omega
  have c2 : (ins w n x \ outs w n x).card ≤ 1 := card_le_one.2 fun u hu v hv => by
    rw [mem_sdiff, mem_ins F, mem_outs F] at hu hv
    rw [o u hu, o v hv]
  rw [c1] at c2
  exact card_le_one.1 c2 _ (by rw [mem_sdiff, mem_ins F, mem_outs F]; exact h1) _ (by rw [mem_sdiff, mem_ins F, mem_outs F]; exact h2)

theorem nbr_known (r : T.Regular) (F : Fit T s bud φ n w) (hne : (nbd w n x).Nonempty)
    (st : ∀ y ∈ nbd w n x, ∃ z ∈ nbd w n x, φ z = T.turn (φ y) (φ x)) {v : Label} (e : T.edge (φ x) v) : ∃ y ∈ nbd w n x, φ y = v := by
  obtain ⟨y, hy⟩ := hne
  refine r.cycle (φ x) (fun v => ∃ y ∈ nbd w n x, φ y = v) ?_ (φ y) (r.rev (nbd_edge r F hy)) ⟨y, hy, rfl⟩ v (r.rev e)
  rintro _ _ ⟨y, hy, rfl⟩
  obtain ⟨z, h1, h2⟩ := st y hy
  exact ⟨z, h1, h2⟩

theorem deg_known (r : T.Regular) (F : Fit T s bud φ n w) (hne : (nbd w n x).Nonempty)
    (st : ∀ y ∈ nbd w n x, ∃ z ∈ nbd w n x, φ z = T.turn (φ y) (φ x)) : (T.nbr (φ x)).card = (nbd w n x).card := by
  refine le_antisymm ?_ (kn_le r F)
  refine le_trans (card_le_card (t := (nbd w n x).image φ) fun v hv => ?_) card_image_le
  obtain ⟨y, hy, e⟩ := nbr_known r F hne st (mem_nbr.1 hv)
  exact mem_image.2 ⟨y, hy, e⟩

/-- a vertex without open darts has all its neighbours -/
theorem closed_all (r : T.Regular) (p : T.Pure) (F : Fit T s bud φ n w) (hx : Lb n x) (h : ∀ y, ¬opn w x y) {v : Label} (e : T.edge (φ x) v) : ∃ y ∈ nbd w n x, φ y = v := by
  obtain ⟨y, hy⟩ := F.touch x hx
  refine nbr_known r F ⟨y, (mem_nbd F).2 (.inr hy)⟩ (fun y hy => ?_) e
  have c : cov w y x := by
    rcases (mem_nbd F).1 hy with k | k
    · exact (no_open r p F h).1 k
    · exact k
  obtain ⟨z, h1, _, h3⟩ := F.face _ _ c
  exact ⟨z, (mem_nbd F).2 (.inl h1), h3.symm⟩

theorem closed_deg (r : T.Regular) (p : T.Pure) (F : Fit T s bud φ n w) (hx : Lb n x) (h : ∀ y, ¬opn w x y) : (T.nbr (φ x)).card = (nbd w n x).card := by
  obtain ⟨y, hy⟩ := F.touch x hx
  refine deg_known r F ⟨y, (mem_nbd F).2 (.inr hy)⟩ fun y hy => ?_
  have c : cov w y x := by
    rcases (mem_nbd F).1 hy with k | k
    · exact (no_open r p F h).1 k
    · exact k
  obtain ⟨z, h1, _, h3⟩ := F.face _ _ c
  exact ⟨z, (mem_nbd F).2 (.inl h1), h3.symm⟩

/-- if the last missing face at `x` lies between two known neighbours, then `x` has all its neighbours -/
theorem closing (r : T.Regular) (p : T.Pure) (F : Fit T s bud φ n w) (h : opn w x y) (o : ∀ y', opn w x y' → y' = y) (hz : cov w x z ∧ ¬cov w z x)
    (e : T.turn (φ z) (φ x) = φ y) : (T.nbr (φ x)).card = (nbd w n x).card := by
  refine deg_known r F ⟨y, (mem_nbd F).2 (.inr h.1)⟩ fun t ht => ?_
  by_cases k : cov w t x
  · obtain ⟨u, h1, _, h3⟩ := F.face _ _ k
    exact ⟨u, (mem_nbd F).2 (.inl h1), h3.symm⟩
  · have k' : cov w x t := ((mem_nbd F).1 ht).resolve_right k
    have : t = z := one_open r p F o h ⟨k', k⟩ hz
    exact ⟨y, (mem_nbd F).2 (.inr h.1), by rw [this, e]⟩
/-- the root is closed: an open dart does not touch it -/
theorem opn_ne1 (r : T.Regular) (p : T.Pure) (F : Fit T s bud φ n w) {a b : ℕ} (h : opn w a b) : a ≠ 1 ∧ b ≠ 1 := by
  have no : ∀ y, ¬opn w 1 y := fun y o => by have := (F.o1 1).2 ⟨y, o⟩; rw [F.ro] at this; cases this
  refine ⟨fun e => no b (e ▸ h), fun e => ?_⟩
  subst e
  exact h.2 ((no_open (y := a) r p F no).1 h.1)
end T25.Lane
