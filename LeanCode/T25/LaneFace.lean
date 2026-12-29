import T25.HullCertFit
import T25.GenHull
/-! # From the rows of a finished lane to a hull of a list

The rows say which labels are neighbours, not on which side a face lies. `orient`: a hull code whose darts are the pairs of neighbours is the triangulation
or its mirror image. One face of the code has to be `fine`: the other side of one of its edges has another third vertex. -/
namespace T25.Lane
open T25.Hull27 T25.Hull27.Atlas Finset
open T25.Gen hiding nx
open T25.HC1 (nx nx_lt nx3 nx_0 nx_1 nx_2 dk)

/-- the darts of the code `F` are the pairs of neighbours -/
structure RowsF (F : ℕ) (ad : ℕ → ℕ → Prop) : Prop where
  lab : ∀ y < 138, 1 ≤ fv F y ∧ fv F y ≤ 25
  inj : ∀ y < 138, ∀ y' < 138, fv F y = fv F y' → fv F (nx y) = fv F (nx y') → y = y'
  dart : ∀ y < 138, ad (fv F y) (fv F (nx y))
  all : ∀ a b, 1 ≤ a → a ≤ 25 → 1 ≤ b → b ≤ 25 → ad a b → ∃ y < 138, fv F y = a ∧ fv F (nx y) = b
  fine : ∃ y < 138, ∃ y' < 138, fv F y' = fv F (nx y) ∧ fv F (nx y') = fv F y ∧ fv F (nx (nx y')) ≠ fv F (nx (nx y))

/-- labels of the vertices with their neighbours -/
structure Nb (T : Atlas) (φ : ℕ → Label) (ad : ℕ → ℕ → Prop) : Prop where
  inj : ∀ x y, 1 ≤ x → x ≤ 25 → 1 ≤ y → y ≤ 25 → φ x = φ y → x = y
  onto : ∀ v, ∃ x, (1 ≤ x ∧ x ≤ 25) ∧ φ x = v
  edge : ∀ x y, 1 ≤ x → x ≤ 25 → 1 ≤ y → y ≤ 25 → (T.edge (φ x) (φ y) ↔ ad x y)

variable {T : Atlas} {φ : ℕ → Label} {ad : ℕ → ℕ → Prop} {F : ℕ}

/-- the dart `y` belongs to a face of `T`, and the other side of its edge has another third vertex -/
def FaceQ (T : Atlas) (φ : ℕ → Label) (F : ℕ) (u v : Label) : Prop := ∃ y < 138, ∃ y' < 138, φ (fv F y) = u ∧ φ (fv F (nx y)) = v ∧
  fv F y' = fv F (nx y) ∧ fv F (nx y') = fv F y ∧ fv F (nx (nx y')) ≠ fv F (nx (nx y)) ∧ T.Tri (φ (fv F y)) (φ (fv F (nx y))) (φ (fv F (nx (nx y))))

theorem tri_or (r : T.Regular) (N : Nb T φ ad) (R : RowsF F ad) {y : ℕ} (h : y < 138) :
    T.Tri (φ (fv F y)) (φ (fv F (nx y))) (φ (fv F (nx (nx y)))) ∨ T.Tri (φ (fv F (nx (nx y)))) (φ (fv F (nx y))) (φ (fv F y)) := by
  have e : ∀ y < 138, T.edge (φ (fv F y)) (φ (fv F (nx y))) := fun y h =>
    (N.edge _ _ (R.lab y h).1 (R.lab y h).2 (R.lab _ (nx_lt h)).1 (R.lab _ (nx_lt h)).2).mpr (R.dart y h)
  have e3 := e _ (nx_lt (nx_lt h))
  rw [nx3] at e3
  exact r.clique _ _ _ (e y h) (e _ (nx_lt h)) e3

theorem FaceQ.rev (r : T.Regular) (N : Nb T φ ad) (R : RowsF F ad) {u v : Label} (h : FaceQ T φ F u v) : FaceQ T φ F v u := by
  obtain ⟨y, hy, y', hy', rfl, rfl, e1, e2, ne, t⟩ := h
  refine ⟨y', hy', y, hy, by rw [e1], by rw [e2], e2.symm, e1.symm, ne.symm, ?_⟩
  rcases tri_or r N R hy' with t' | t'
  · exact t'
  · exfalso
    have a := t'.rot.a.next
    rw [e1, e2] at a
    have b := t.a.next
    rw [b] at a
    exact ne (N.inj _ _ (R.lab _ (nx_lt (nx_lt hy'))).1 (R.lab _ (nx_lt (nx_lt hy'))).2 (R.lab _ (nx_lt (nx_lt hy))).1 (R.lab _ (nx_lt (nx_lt hy))).2 a.symm)

theorem FaceQ.rot (r : T.Regular) (N : Nb T φ ad) (R : RowsF F ad) {u v : Label} (h : FaceQ T φ F u v) : FaceQ T φ F v (T.turn u v) := by
  obtain ⟨y, hy, y', hy', rfl, rfl, e1, e2, ne, t⟩ := h
  have ⟨a1, a2⟩ := R.lab y hy; have ⟨b1, b2⟩ := R.lab _ (nx_lt hy); have ⟨c1, c2⟩ := R.lab _ (nx_lt (nx_lt hy))
  obtain ⟨z, hz, f1, f2⟩ := R.all _ _ c1 c2 b1 b2 ((N.edge _ _ c1 c2 b1 b2).mp (r.rev t.b.edge))
  refine ⟨nx y, nx_lt hy, z, hz, rfl, by rw [t.a.next], f1, f2, ?_, by rw [nx3]; exact t.rot⟩
  rw [nx3]
  intro k
  have : nx z = y' := R.inj _ (nx_lt hz) _ hy' (by rw [f2, e1]) (by rw [k, e2])
  subst this
  exact ne (by rw [nx3, f1])

theorem FaceQ.all (r : T.Regular) (conn : Linked (relation T) (support (relation T))) (N : Nb T φ ad) (R : RowsF F ad) {u v : Label} (h : FaceQ T φ F u v) :
    ∀ x y, T.edge x y → FaceQ T φ F x y := by
  have cyc {w x : Label} (h : FaceQ T φ F x w) (e : T.edge x w) : ∀ y, T.edge y w → FaceQ T φ F y w := fun y ey =>
    r.cycle w (fun x => FaceQ T φ F x w) (fun x _ q => (q.rot r N R).rev r N R) x e h y ey
  have ed {x y : Label} (h : FaceQ T φ F x y) : T.edge x y := by
    obtain ⟨_, _, _, _, rfl, rfl, _, _, _, t⟩ := h; exact t.a.edge
  have sup {x y : Label} (e : T.edge x y) : x ∈ support (relation T) := by rw [mem_support]; exact ⟨y, by simpa [relation] using e⟩
  have key := conn (fun w => ∀ y, T.edge y w → FaceQ T φ F y w) (by
    intro i j hi hj e p
    have e : T.edge i j := by simpa [relation] using e
    exact cyc ((p j (r.rev e)).rev r N R) e) v (sup (r.rev (ed h))) (cyc h (ed h))
  exact fun x y e => key y (sup (r.rev e)) x e

theorem FaceQ.fit (r : T.Regular) (conn : Linked (relation T) (support (relation T))) (N : Nb T φ ad) (R : RowsF F ad) {u v : Label} (h : FaceQ T φ F u v) : Fit T F := by
  refine ⟨φ, N.inj, fun i hi => ?_⟩
  have h0 : 3 * i < 138 := by omega
  have e := (N.edge _ _ (R.lab _ h0).1 (R.lab _ h0).2 (R.lab _ (nx_lt h0)).1 (R.lab _ (nx_lt h0)).2).mpr (R.dart _ h0)
  obtain ⟨y, hy, _, _, a, b, _, _, _, t⟩ := h.all r conn N R _ _ e
  have : y = 3 * i := R.inj _ hy _ h0 (N.inj _ _ (R.lab _ hy).1 (R.lab _ hy).2 (R.lab _ h0).1 (R.lab _ h0).2 a)
    (N.inj _ _ (R.lab _ (nx_lt hy)).1 (R.lab _ (nx_lt hy)).2 (R.lab _ (nx_lt h0)).1 (R.lab _ (nx_lt h0)).2 b)
  subst this
  rw [nx_0, nx_1] at t; exact t

/-- **the code is the triangulation or its mirror image** -/
theorem orient (r : T.Regular) (p : T.Pure) (conn : Linked (relation T) (support (relation T))) (N : Nb T φ ad) (R : RowsF F ad) : Fit T F ∨ Fit (Gen.flip T) F := by
  obtain ⟨y, hy, y', hy', e1, e2, ne⟩ := R.fine
  rcases tri_or r N R hy with t | t
  · exact .inl (FaceQ.fit r conn N R ⟨y, hy, y', hy', rfl, rfl, e1, e2, ne, t⟩)
  · refine .inr (FaceQ.fit (T := Gen.flip T) (flip_regular r p) conn ⟨N.inj, N.onto, N.edge⟩ R ⟨y, hy, y', hy', rfl, rfl, e1, e2, ne, ?_⟩)
    exact ⟨⟨r.rev t.b.edge, t.b.next⟩, ⟨r.rev t.a.edge, t.a.next⟩, ⟨r.rev t.c.edge, t.c.next⟩⟩
end T25.Lane
