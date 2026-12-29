import T25.HullCertUse9
import T25.HullCertPGeo

/-! # Nine labels without pairing of the two faces of a side

The loss of a long side is charged to each face alone. Then the value of a hull is a sum over its faces, and the labels may be any function on the vertices, for
example a function of the degree and of the degrees of the neighbours. `rule_atlas`: the statement for the triangulation; `rule_labels`: the statement for vertices
numbered from 1 to 25 with an adjacency relation (every 3-clique is a face). -/
noncomputable section
namespace T25.HC9
open Finset T25.Hull27 CaseGeometry T25.Gen
open T25.Cls (wt)
open T25.HC1 (turn_ne Dat Good bt bt_lt tri_facts tri_bound cq long)
open scoped Classical

/-- the loss of three long sides -/
def own (e : ℕ) : ℕ := (bt e 0 18 - 131072) + (bt e 24 18 - 131072) + (bt e 48 18 - 131072)
/-- `h0 + t` is a lower bound for a face whose corners have the numbers `a b c` = label + 16 (colour of the vertex behind the opposite side) -/
def Gives (C : Dat) (DT h0 a b c t : ℕ) : Prop := ∃ v, Good C (qk DT a) (qk DT b) (qk DT c) v ∧ ∀ l0 l1 l2 : Bool, h0 + t ≤ v l0 l1 l2

variable {C : Dat} {dl th DT h0 a b c e t : ℕ}
theorem Ent.gives (h : Ent C DT h0 e) (ht : t + own e ≤ e / 2 ^ 96) : Gives C DT h0 (bt e 72 8) (bt e 80 8) (bt e 88 8) t := by
  obtain ⟨v, g, b⟩ := h.ex
  refine ⟨v, g, fun l0 l1 l2 => ?_⟩
  have b := b l0 l1 l2
  unfold own at ht
  generalize e / 2 ^ 96 = E at *
  generalize bt e 0 18 = x at *; generalize bt e 24 18 = y at *; generalize bt e 48 18 = z at *
  generalize v l0 l1 l2 = w at *
  cases l0 <;> cases l1 <;> cases l2 <;> simp only [Bool.toNat_false, Bool.toNat_true] at b <;> omega
theorem Gives.swap (h : Gives C DT h0 a b c t) : Gives C DT h0 b a c t := by
  obtain ⟨v, g, b⟩ := h; exact ⟨_, g.swap, fun x y z => b y x z⟩
theorem Gives.rot (h : Gives C DT h0 a b c t) : Gives C DT h0 b c a t := by
  obtain ⟨v, g, b⟩ := h; exact ⟨_, g.rot, fun x y z => b z x y⟩

/-- the checks of a table that are needed here -/
structure RuleOK (C : Dat) (dl th DT h0 : ℕ) : Prop where
  ok : C.OK
  wts : ∀ r ≤ 8, wt C.T.d (16 * r) = ww dl r
  thr : 2 ^ 26 * 1039625521 + 64 * 6283186 * (25 * C.m) + 25000000 * Face.K.sum C.H ≤ 64 * (th + 46000000 * h0) + 625000000 * C.H.getD 0 0

/-- **The sum over the faces of the triangulation of a minimizer is small**, for all labels `la` of the vertices. -/
theorem rule_atlas (k : RuleOK C dl th DT h0) (h07 : Known) {Y : Config} (hY : minimizes Y) (A : Faceted Y) {T : Atlas} (hT : T = A.atlas ∨ T = flip A.atlas)
    (la : Label → ℕ) (la8 : ∀ p, la p ≤ 8) (f : Finset Label → ℕ)
    (face : ∀ x y z, T.Tri x y z → Gives C DT h0 (la x + 16 * colour DT (la (T.turn z y))) (la y + 16 * colour DT (la (T.turn x z))) (la z + 16 * colour DT (la (T.turn y x))) (f {x, y, z})) :
    1000000 * ∑ s ∈ T.surface, f s < th + 6283186 * ∑ p, ww dl (la p) := by
  have q (x w : Label) : qk DT (la x + 16 * colour DT (la w)) = cq (fun p => colour DT (la p)) la x w := qk_eq DT (lt_of_le_of_lt (la8 x) (by norm_num))
  obtain ⟨r, pure, cnt, key⟩ := tri_bound (col := fun p => colour DT (la p)) (lb := la) h07 hY A k.ok hT (fun _ => colour_lt _ _)
    (fun s => ((h0 : ℝ) + f s) / 2 ^ 20 - 12) (fun x y z tr => by
      obtain ⟨v, g, b⟩ := face x y z tr
      rw [q, q, q] at g
      refine ⟨v, g, sub_le_sub_right (div_le_div_of_nonneg_right ?_ (by positivity)) 12⟩
      have := (Nat.cast_le (α := ℝ)).mpr (b (long Y y z) (long Y x z) (long Y x y))
      push_cast at this; exact this)
  have c := Atlas.Regular.face_count r pure
  rw [cnt, Fintype.card_coe] at c
  have c46 : T.surface.card = 46 := by omega
  have s1 : ∑ s ∈ T.surface, (((h0 : ℝ) + f s) / 2 ^ 20 - 12) = (46 * h0 + ((∑ s ∈ T.surface, f s : ℕ) : ℝ)) / 2 ^ 20 - 552 := by
    rw [sum_sub_distrib, ← sum_div, sum_add_distrib, Nat.cast_sum]; simp only [sum_const, c46, nsmul_eq_mul]; norm_num
  have s2 : ∑ p, ((C.m : ℝ) / 2 ^ 20 + wt C.T.d (16 * la p) / 2 ^ 20) = (25 * C.m + ((∑ p, ww dl (la p) : ℕ) : ℝ)) / 2 ^ 20 := by
    have a : ∀ p ∈ (univ : Finset Label), ((C.m : ℝ) / 2 ^ 20 + wt C.T.d (16 * la p) / 2 ^ 20) = (C.m : ℝ) / 2 ^ 20 + (ww dl (la p) : ℕ) / 2 ^ 20 := fun p _ => by
      rw [k.wts _ (la8 p)]
    rw [sum_congr rfl a, sum_add_distrib, ← sum_div, ← sum_div, ← Nat.cast_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [s1, s2] at key
  have emin := (h07.s07 Y hY).1
  have thr := thr_of k.thr
  have pi := Real.pi_lt_d6
  by_contra no
  have RS := (Nat.cast_le (α := ℝ)).mpr (Nat.not_lt.mp no)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at RS
  have w0 : (0 : ℝ) ≤ 25 * C.m + ((∑ p, ww dl (la p) : ℕ) : ℝ) := add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have pw := mul_le_mul_of_nonneg_right pi.le w0
  generalize ((∑ p, ww dl (la p) : ℕ) : ℝ) = W at *
  generalize ((∑ s ∈ T.surface, f s : ℕ) : ℝ) = H at *
  generalize Face.e0 C.H = e at *
  generalize energy Y = q at *
  generalize U = u at *
  push_cast at RS
  have k : e + ((46 * h0 + H) / 2 ^ 20 - 552) - 2 * (Real.pi * (25 * C.m + W)) / 2 ^ 20 ≤ 2 * q := by
    refine le_trans (le_of_eq ?_) key; ring
  generalize Real.pi * (25 * C.m + W) = pp at *
  linarith

/-! ### Vertices with numbers -/
/-- the triples of vertices `x < y < z` from 1 to 25 -/
@[irreducible] def Tr : Finset (ℕ × ℕ × ℕ) := ((Icc 1 25) ×ˢ (Icc 1 25) ×ˢ (Icc 1 25)).filter fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2
theorem mem_Tr {x y z : ℕ} : (x, y, z) ∈ Tr ↔ (x ∈ Icc 1 25 ∧ y ∈ Icc 1 25 ∧ z ∈ Icc 1 25) ∧ x < y ∧ y < z := by unfold Tr; simp only [mem_filter, mem_product]
def clq (ad : ℕ → ℕ → Bool) (t : ℕ × ℕ × ℕ) : Bool := ad t.1 t.2.1 && ad t.1 t.2.2 && ad t.2.1 t.2.2
/-- numbers of the vertices of the triangulation, `ad` is the adjacency -/
structure Num (T : Atlas) (φ : ℕ → Label) (ad : ℕ → ℕ → Bool) : Prop where
  inj : ∀ x ∈ Icc 1 25, ∀ y ∈ Icc 1 25, φ x = φ y → x = y
  ad : ∀ x ∈ Icc 1 25, ∀ y ∈ Icc 1 25, (ad x y = true ↔ T.edge (φ x) (φ y))

variable {T : Atlas} {φ : ℕ → Label} {ad : ℕ → ℕ → Bool}
theorem Num.surj (N : Num T φ ad) (p : Label) : ∃ x ∈ Icc 1 25, φ x = p := by
  have card : ((Icc 1 25).image φ) = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn fun x hx y hy e => N.inj x hx y hy e]; simp
  have := mem_univ p; rw [← card] at this
  obtain ⟨v, h, e⟩ := mem_image.mp this
  exact ⟨v, h, e⟩

theorem set_perm {α : Type*} [DecidableEq α] (a b c : α) : ({a, b, c} : Finset α) = {c, b, a} := by ext q; simp only [mem_insert, mem_singleton]; tauto
/-- the face with the three numbers -/
def tri (φ : ℕ → Label) (s : ℕ × ℕ × ℕ) : Finset Label := {φ s.1, φ s.2.1, φ s.2.2}
theorem Num.tri_inj (N : Num T φ ad) : ∀ s ∈ Tr, ∀ s' ∈ Tr, tri φ s = tri φ s' → s = s' := by
  rintro ⟨x, y, z⟩ m ⟨x', y', z'⟩ m' e
  obtain ⟨⟨hx, hy, hz⟩, l1, l2⟩ := mem_Tr.mp m
  obtain ⟨⟨hx', hy', hz'⟩, l1', l2'⟩ := mem_Tr.mp m'
  have k {a : ℕ} (ha : a ∈ Icc 1 25) (h : φ a ∈ tri φ (x', y', z')) : a = x' ∨ a = y' ∨ a = z' := by
    simp only [tri, mem_insert, mem_singleton] at h
    rcases h with h | h | h
    · exact .inl (N.inj _ ha _ hx' h)
    · exact .inr (.inl (N.inj _ ha _ hy' h))
    · exact .inr (.inr (N.inj _ ha _ hz' h))
  have k' {a : ℕ} (ha : a ∈ Icc 1 25) (h : φ a ∈ tri φ (x, y, z)) : a = x ∨ a = y ∨ a = z := by
    simp only [tri, mem_insert, mem_singleton] at h
    rcases h with h | h | h
    · exact .inl (N.inj _ ha _ hx h)
    · exact .inr (.inl (N.inj _ ha _ hy h))
    · exact .inr (.inr (N.inj _ ha _ hz h))
  have a1 := k hx (by rw [← e]; simp [tri])
  have a2 := k hy (by rw [← e]; simp [tri])
  have a3 := k hz (by rw [← e]; simp [tri])
  have b1 := k' hx' (by rw [e]; simp [tri])
  have : x = x' ∧ y = y' ∧ z = z' := by omega
  obtain ⟨rfl, rfl, rfl⟩ := this; rfl
theorem Num.lift (N : Num T φ ad) (val : ℕ × ℕ × ℕ → ℕ) : ∃ f : Finset Label → ℕ, ∀ s ∈ Tr, f (tri φ s) = val s := by
  refine ⟨fun t => if q : ∃ s ∈ Tr, tri φ s = t then val q.choose else 0, fun s hs => ?_⟩
  have q : ∃ s' ∈ Tr, tri φ s' = tri φ s := ⟨s, hs, rfl⟩
  show (if q : ∃ s' ∈ Tr, tri φ s' = tri φ s then val q.choose else 0) = _
  rw [dif_pos q]; congr 1
  exact N.tri_inj _ q.choose_spec.1 _ hs q.choose_spec.2
/-- every clique is a face -/
theorem Num.face (N : Num T φ ad) (r : T.Regular) {s : ℕ × ℕ × ℕ} (m : s ∈ Tr) (c : clq ad s = true) : tri φ s ∈ T.surface := by
  obtain ⟨x, y, z⟩ := s
  obtain ⟨⟨hx, hy, hz⟩, -, -⟩ := mem_Tr.mp m
  simp only [clq, Bool.and_eq_true] at c
  have e1 := (N.ad _ hx _ hy).mp c.1.1; have e2 := (N.ad _ hx _ hz).mp c.1.2; have e3 := (N.ad _ hy _ hz).mp c.2
  have tl {p q s : Label} (t : T.Tri p q s) : ({p, q, s} : Finset Label) ∈ T.surface := by
    refine mem_image.mpr ⟨⟨(p, q), t.a.edge⟩, mem_univ _, ?_⟩
    show ({p, q, T.turn p q} : Finset Label) = _; rw [t.a.next]
  show ({φ x, φ y, φ z} : Finset Label) ∈ _
  rcases r.clique _ _ _ e1 e3 (r.rev e2) with t | t
  · exact tl t
  · have := tl t
    rwa [set_perm] at this

/-- the vertex `u` is behind the side `y z` of the face `x y z` -/
def Beh (ad : ℕ → ℕ → Bool) (x y z u : ℕ) : Prop := u ∈ Icc 1 25 ∧ u ≠ x ∧ ad y u = true ∧ ad z u = true

set_option maxHeartbeats 2000000 in
/-- **The inequality for numbered vertices**: `val` is a lower bound for every 3-clique `x < y < z`, `lb` are the labels. -/
theorem rule_labels (k : RuleOK C dl th DT h0) (h07 : Known) {Y : Config} (hY : minimizes Y) (A : Faceted Y) (hT : T = A.atlas ∨ T = flip A.atlas)
    (N : Num T φ ad) (lb : ℕ → ℕ) (lb8 : ∀ x ∈ Icc 1 25, lb x ≤ 8) (val : ℕ × ℕ × ℕ → ℕ)
    (h : ∀ x y z u v w, (x, y, z) ∈ Tr → clq ad (x, y, z) = true → Beh ad x y z u → Beh ad y x z v → Beh ad z x y w →
      Gives C DT h0 (lb x + 16 * colour DT (lb u)) (lb y + 16 * colour DT (lb v)) (lb z + 16 * colour DT (lb w)) (val (x, y, z))) :
    1000000 * ∑ s ∈ Tr with clq ad s = true, val s < th + 6283186 * ∑ x ∈ Icc 1 25, ww dl (lb x) := by
  obtain ⟨r, pure, cnt⟩ := tri_facts h07 hY A hT
  choose ψ p1 p2 using N.surj
  have back (v : ℕ) (hv : v ∈ Icc 1 25) : ψ (φ v) = v := N.inj _ (p1 _) _ hv (p2 _)
  obtain ⟨f, fv⟩ := N.lift val
  have mt {x y z : ℕ} : (x, y, z) ∈ Tr ↔ (x ∈ Icc 1 25 ∧ y ∈ Icc 1 25 ∧ z ∈ Icc 1 25) ∧ x < y ∧ y < z := mem_Tr
  have la8 (p : Label) : lb (ψ p) ≤ 8 := lb8 _ (p1 p)
  have adj (p q : Label) : ad (ψ p) (ψ q) = true ↔ T.edge p q := by rw [N.ad _ (p1 p) _ (p1 q), p2, p2]
  -- the bound for ordered faces
  have ord : ∀ x y z, T.Tri x y z → ∀ a b c, (a = ψ x ∧ b = ψ y ∧ c = ψ z) → Gives C DT h0 (lb a + 16 * colour DT (lb (ψ (T.turn z y)))) (lb b + 16 * colour DT (lb (ψ (T.turn x z))))
      (lb c + 16 * colour DT (lb (ψ (T.turn y x)))) (f {x, y, z}) := by
    intro x y z t a b c ⟨ea, eb, ec⟩
    have b1 := turn_ne r pure t
    have b2 := turn_ne r pure t.rot
    have b3 := turn_ne r pure t.rot.rot
    have e1 := t.a.edge; have e2 := t.b.edge; have e3 := t.c.edge
    -- the vertices behind the sides
    have bh {p q s : Label} (e : T.edge q s) (ne : T.turn s q ≠ p) : Beh ad (ψ p) (ψ q) (ψ s) (ψ (T.turn s q)) := by
      obtain ⟨j, tj⟩ := pure _ _ (r.rev e)
      rw [tj.a.next] at ne ⊢
      exact ⟨p1 _, fun h => ne (by rw [← p2 j, h, p2]), (adj _ _).mpr tj.b.edge, (adj _ _).mpr (r.rev tj.c.edge)⟩
    have sw {p q s u : ℕ} (h : Beh ad p q s u) : Beh ad p s q u := ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩
    have B1 : Beh ad a b c (ψ (T.turn z y)) := by rw [ea, eb, ec]; exact bh e2 b1
    have B2 : Beh ad b c a (ψ (T.turn x z)) := by rw [ea, eb, ec]; exact bh e3 b2
    have B3 : Beh ad c a b (ψ (T.turn y x)) := by rw [ea, eb, ec]; exact bh e1 b3
    have ab : ad a b = true := by rw [ea, eb]; exact (adj _ _).mpr e1
    have bc : ad b c = true := by rw [eb, ec]; exact (adj _ _).mpr e2
    have ca : ad c a = true := by rw [ec, ea]; exact (adj _ _).mpr e3
    have ba : ad b a = true := by rw [ea, eb]; exact (adj _ _).mpr (r.rev e1)
    have cb : ad c b = true := by rw [eb, ec]; exact (adj _ _).mpr (r.rev e2)
    have ac : ad a c = true := by rw [ec, ea]; exact (adj _ _).mpr (r.rev e3)
    have ma : a ∈ Icc 1 25 := ea ▸ p1 x
    have mb : b ∈ Icc 1 25 := eb ▸ p1 y
    have mc : c ∈ Icc 1 25 := ec ▸ p1 z
    have nab : a ≠ b := fun h => r.ne e1 (by rw [← p2 x, ← p2 y, ← ea, ← eb, h])
    have nbc : b ≠ c := fun h => r.ne e2 (by rw [← p2 y, ← p2 z, ← eb, ← ec, h])
    have nca : c ≠ a := fun h => r.ne e3 (by rw [← p2 z, ← p2 x, ← ec, ← ea, h])
    have pa : φ a = x := by rw [ea, p2]
    have pb : φ b = y := by rw [eb, p2]
    have pc : φ c = z := by rw [ec, p2]
    generalize ψ (T.turn z y) = u at *; generalize ψ (T.turn x z) = v at *; generalize ψ (T.turn y x) = w at *
    have cq3 {i j k : ℕ} (h1 : ad i j = true) (h2 : ad i k = true) (h3 : ad j k = true) : clq ad (i, j, k) = true := by simp [clq, h1, h2, h3]
    have val_eq {i j k : ℕ} (m : (i, j, k) ∈ Tr) (e : ({φ i, φ j, φ k} : Finset Label) = {x, y, z}) : f {x, y, z} = val (i, j, k) := by rw [← e]; exact fv (i, j, k) m
    rcases lt_or_gt_of_ne nab with l1 | l1 <;> rcases lt_or_gt_of_ne nbc with l2 | l2 <;> rcases lt_or_gt_of_ne nca with l3 | l3
    · omega
    · have m : (a, b, c) ∈ Tr := mt.mpr ⟨⟨ma, mb, mc⟩, l1, l2⟩
      rw [val_eq m (by rw [pa, pb, pc])]
      exact h _ _ _ _ _ _ m (cq3 ab ac bc) B1 (sw B2) B3
    · have m : (c, a, b) ∈ Tr := mt.mpr ⟨⟨mc, ma, mb⟩, l3, l1⟩
      rw [val_eq m (by rw [pa, pb, pc]; ext q; simp only [mem_insert, mem_singleton]; tauto)]
      exact (h _ _ _ _ _ _ m (cq3 ca cb ab) B3 (sw B1) B2).rot
    · have m : (a, c, b) ∈ Tr := mt.mpr ⟨⟨ma, mc, mb⟩, l3, l2⟩
      rw [val_eq m (by rw [pa, pb, pc]; ext q; simp only [mem_insert, mem_singleton]; tauto)]
      exact (h _ _ _ _ _ _ m (cq3 ac ab cb) (sw B1) B3 (sw B2)).rot.swap.rot.rot
    · have m : (b, c, a) ∈ Tr := mt.mpr ⟨⟨mb, mc, ma⟩, l2, l3⟩
      rw [val_eq m (by rw [pa, pb, pc]; ext q; simp only [mem_insert, mem_singleton]; tauto)]
      exact (h _ _ _ _ _ _ m (cq3 bc ba ca) B2 (sw B3) B1).rot.rot
    · have m : (b, a, c) ∈ Tr := mt.mpr ⟨⟨mb, ma, mc⟩, l1, l3⟩
      rw [val_eq m (by rw [pa, pb, pc]; ext q; simp only [mem_insert, mem_singleton]; tauto)]
      exact (h _ _ _ _ _ _ m (cq3 ba bc ac) (sw B2) B1 (sw B3)).swap
    · have m : (c, b, a) ∈ Tr := mt.mpr ⟨⟨mc, mb, ma⟩, l2, l1⟩
      rw [val_eq m (by rw [pa, pb, pc]; ext q; simp only [mem_insert, mem_singleton]; tauto)]
      exact (h _ _ _ _ _ _ m (cq3 cb ca ba) (sw B3) B2 (sw B1)).swap.rot.rot
    · omega
  have key := rule_atlas k h07 hY A hT (fun p => lb (ψ p)) la8 f fun x y z t => ord x y z t _ _ _ ⟨rfl, rfl, rfl⟩
  have w : ∑ p, ww dl (lb (ψ p)) = ∑ x ∈ Icc 1 25, ww dl (lb x) :=
    sum_nbij' ψ φ (fun p _ => p1 p) (fun _ _ => mem_univ _) (fun p _ => p2 p) (fun v hv => back v hv) (fun p _ => rfl)
  rw [w] at key
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) key
  have e1 : ∑ s ∈ Tr with clq ad s = true, val s = ∑ s ∈ Tr with clq ad s = true, f (tri φ s) := sum_congr rfl fun s hs => (fv s (mem_filter.mp hs).1).symm
  have e2 : ∑ s ∈ Tr with clq ad s = true, f (tri φ s) = ∑ t ∈ (Tr.filter fun s => clq ad s = true).image (tri φ), f t :=
    (sum_image fun s hs s' hs' e => N.tri_inj s (mem_filter.mp hs).1 s' (mem_filter.mp hs').1 e).symm
  rw [e1, e2]
  exact sum_le_sum_of_subset fun t ht => by obtain ⟨s, hs, rfl⟩ := mem_image.mp ht; exact N.face r (mem_filter.mp hs).1 (mem_filter.mp hs).2

/-- **The form for a program** that adds `V s` for some of the cliques: `V s = 0` (type not in the table) or `M + t` with the bound `t`. If the sum is large
enough, all 46 faces were found. -/
theorem rule_count (k : RuleOK C dl th DT h0) (h07 : Known) {Y : Config} (hY : minimizes Y) (A : Faceted Y) (hT : T = A.atlas ∨ T = flip A.atlas)
    (N : Num T φ ad) (lb : ℕ → ℕ) (lb8 : ∀ x ∈ Icc 1 25, lb x ≤ 8) {M m : ℕ} (m0 : 0 < m) (hM : 46 * m ≤ M) (V : ℕ × ℕ × ℕ → ℕ)
    (h : ∀ x y z, (x, y, z) ∈ Tr → clq ad (x, y, z) = true → V (x, y, z) = 0 ∨ ∃ t, V (x, y, z) = M + t ∧ t < m ∧
      ∀ u v w, Beh ad x y z u → Beh ad y x z v → Beh ad z x y w →
        Gives C DT h0 (lb x + 16 * colour DT (lb u)) (lb y + 16 * colour DT (lb v)) (lb z + 16 * colour DT (lb w)) t)
    {S : ℕ} (hS : S ≤ ∑ s ∈ Tr with clq ad s = true, V s) {wL : ℕ → ℕ} (hw : ∀ r ≤ 8, 6283186 * ww dl r ≤ 1000000 * wL r) {b : ℕ} (hb : th ≤ 1000000 * b) :
    ¬ 46 * M + b + ∑ x ∈ Icc 1 25, wL (lb x) ≤ S := by
  intro no
  obtain ⟨r, pure, cnt⟩ := tri_facts h07 hY A hT
  have c := Atlas.Regular.face_count r pure
  rw [cnt, Fintype.card_coe] at c
  obtain ⟨K, eK⟩ : ∃ K, K = Tr.filter fun s => clq ad s = true := ⟨_, rfl⟩
  have mK (s) : s ∈ K ↔ s ∈ Tr ∧ clq ad s = true := by rw [eK, mem_filter]
  have cK : K.card ≤ 46 := by
    have : (K.image (tri φ)).card ≤ T.surface.card := card_le_card fun t ht => by
      obtain ⟨s, hs, rfl⟩ := mem_image.mp ht; exact N.face r ((mK _).mp hs).1 ((mK _).mp hs).2
    rw [card_image_of_injOn fun s hs s' hs' e => N.tri_inj s ((mK _).mp hs).1 s' ((mK _).mp hs').1 e] at this
    omega
  have h' (s) (hs : s ∈ K) := h s.1 s.2.1 s.2.2 ((mK _).mp hs).1 ((mK _).mp hs).2
  obtain ⟨G, eG⟩ : ∃ G, G = K.filter fun s => V s ≠ 0 := ⟨_, rfl⟩
  have mG (s) : s ∈ G ↔ s ∈ K ∧ V s ≠ 0 := by rw [eG, mem_filter]
  have sG : ∑ s ∈ K, V s = ∑ s ∈ G, V s := by rw [eG]; exact (sum_filter_ne_zero K).symm
  have uG : ∑ s ∈ G, V s ≤ G.card * (M + (m - 1)) := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun s hs => ?_
    obtain ⟨hs, n0⟩ := (mG _).mp hs
    rcases h' s hs with e | ⟨t, e, lt, -⟩
    · exact absurd e n0
    · have e : V s = M + t := e
      omega
  have GK : G.card ≤ K.card := by rw [eG]; exact card_le_card (filter_subset _ _)
  have cG : G.card = 46 := by
    by_contra ne
    have : G.card ≤ 45 := by omega
    have := Nat.mul_le_mul_right (M + (m - 1)) this
    rw [← eK, sG] at hS
    omega
  have all : G = K := eq_of_subset_of_card_le (by rw [eG]; exact filter_subset _ _) (by omega)
  have kk : K.card = 46 := by omega
  have key := rule_labels k h07 hY A hT N lb lb8 (fun s => V s - M) fun x y z u v w m1 c1 b1 b2 b3 => by
    have hs : (x, y, z) ∈ K := (mK _).mpr ⟨m1, c1⟩
    have n0 : V (x, y, z) ≠ 0 := by rw [← all] at hs; exact ((mG _).mp hs).2
    rcases h x y z m1 c1 with e | ⟨t, e, -, g⟩
    · exact absurd e n0
    · show Gives C DT h0 _ _ _ (V (x, y, z) - M); rw [e, Nat.add_sub_cancel_left]; exact g u v w b1 b2 b3
  have s2 : ∑ s ∈ K, V s = 46 * M + ∑ s ∈ K, (V s - M) := by
    rw [← kk, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_congr rfl fun s hs => ?_
    have n0 : V s ≠ 0 := by rw [← all] at hs; exact ((mG _).mp hs).2
    rcases h' s hs with e | ⟨t, e, -, -⟩
    · exact absurd e n0
    · have e : V s = M + t := e
      omega
  have ws : 6283186 * ∑ x ∈ Icc 1 25, ww dl (lb x) ≤ 1000000 * ∑ x ∈ Icc 1 25, wL (lb x) := by
    rw [mul_sum, mul_sum]; exact sum_le_sum fun x hx => hw _ (lb8 x hx)
  rw [← eK] at hS key
  rw [s2] at hS
  generalize ∑ s ∈ K, (V s - M) = Q at *
  generalize ∑ x ∈ Icc 1 25, ww dl (lb x) = W at *
  generalize ∑ x ∈ Icc 1 25, wL (lb x) = W' at *
  omega
end T25.HC9
#print axioms T25.HC9.rule_atlas
#print axioms T25.HC9.rule_labels
#print axioms T25.HC9.rule_count
