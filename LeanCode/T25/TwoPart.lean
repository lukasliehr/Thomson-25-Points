import T25.TwoNode
import T25.TwoPartD

/-! A node is accepted when the tests of all blocks of rows are accepted. -/

namespace T25.Two

/-- The statement of the node for the first `k` rows. -/
def Upto (D : Node) (k : ℕ) : Prop := geoOK D = true ∧ (freeQ D).2 = true ∧ ∀ r x : ℝ, (D.rc : ℝ) ≤ D.d * r → D.d * r < lastN D.rc (D.rl.take k) →
  (D.xc : ℝ) ≤ D.e * x → D.e * x < lastN D.xc D.xl →
  0 ≤ ev (scaleP D.E (ballQ D)).1 r + ev (scaleP D.E (ballQ D)).2.1 r * x + ev (scaleP D.E (ballQ D)).2.2 r * x ^ 2 →
  0 ≤ evQ (freeQ D).1 r x

theorem blk_sound {D : Node} {a b : ℕ} {mus : List (List (ℕ × ℕ × ℕ))} (h : nodeBlk a b mus D = true) :
    geoOK D = true ∧ (freeQ D).2 = true ∧ ∀ r x : ℝ, (lastN D.rc (D.rl.take a) : ℝ) ≤ D.d * r → D.d * r < lastN D.rc (D.rl.take (a + b)) →
      (D.xc : ℝ) ≤ D.e * x → D.e * x < lastN D.xc D.xl →
      0 ≤ ev (scaleP D.E (ballQ D)).1 r + ev (scaleP D.E (ballQ D)).2.1 r * x + ev (scaleP D.E (ballQ D)).2.2 r * x ^ 2 →
      0 ≤ evQ (freeQ D).1 r x := by
  have h' : (geoOK D && ((freeQ D).2 && boxesOK D.v D.vx (2 * D.L + 4) D.L D.d (lastN D.rc (D.rl.take a)) ((D.rl.drop a).take b) D.e D.xc D.xl mus (freeQ D).1
    (scaleP D.E (ballQ D)))) = true := h
  clear h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h'
  obtain ⟨g, ok, box⟩ := h'
  obtain ⟨-, -, -, -, -, d0, e0, -⟩ := geo_sound g
  have e : lastN (lastN D.rc (D.rl.take a)) ((D.rl.drop a).take b) = lastN D.rc (D.rl.take (a + b)) := by
    have := lastN_drop D.rc a (D.rl.take (a + b))
    rwa [List.take_take, Nat.min_eq_left (Nat.le_add_right a b), List.drop_take, Nat.add_sub_cancel_left] at this
  exact ⟨g, ok, fun r x r0 r1 x0 x1 hg => boxes_sound box (by omega) d0 e0 r0 (by rwa [e]) x0 x1 hg⟩

theorem Upto.start {D : Node} {b : ℕ} {mus : List (List (ℕ × ℕ × ℕ))} (h : nodeBlk 0 b mus D = true) : Upto D b := by
  obtain ⟨g, ok, p⟩ := blk_sound h
  rw [Nat.zero_add] at p
  exact ⟨g, ok, p⟩

theorem Upto.step {D : Node} {a : ℕ} (h : Upto D a) {b : ℕ} {mus : List (List (ℕ × ℕ × ℕ))} (h1 : nodeBlk a b mus D = true) : Upto D (a + b) := by
  obtain ⟨g, ok, p1⟩ := h
  obtain ⟨-, -, p2⟩ := blk_sound h1
  refine ⟨g, ok, fun r x r0 r1 x0 x1 hg => ?_⟩
  rcases lt_or_ge ((D.d : ℝ) * r) (lastN D.rc (D.rl.take a)) with h | h
  · exact p1 r x r0 h x0 x1 hg
  · exact p2 r x h r1 x0 x1 hg

theorem Upto.ok {D : Node} {k : ℕ} (h : Upto D k) (hk : D.rl.length ≤ k) : NodeOK D := by
  unfold Upto at h
  rwa [List.take_of_length_le hk] at h

end T25.Two
#print axioms T25.Two.Upto.ok
#print axioms T25.Two.Upto.step
