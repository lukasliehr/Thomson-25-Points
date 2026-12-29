import T25.EightDeg
import T25.GenHull

/-! # The hull of every minimizer is a row of the list, from the parts

`Excluded FL S L`: everything that the certificates and searches have to give. `FL` are the hulls that stay (the hulls of the valley), `S` the classes with one
vertex of degree 8 that are searched, `L` the classes and regions with all degrees at most 7. For 25 points the numbers of vertices are
`n5 = 12 + 2 z + y - 2 x` and `n6 = 13 - 3 z + x - 2 y` with `x`, `y`, `z` vertices of degree 4, 7, 8. -/
namespace T25.C8
open T25.CaseGeometry

/-- the numbers of vertices of the degrees 4 to 8 -/
theorem counts (h07 : Known) {Y : Config} (hY : minimizes Y) (A : Faceted Y) (le : ∀ v, (A.atlas.nbr v).card ≤ 8) :
    nd A 4 + (nd A 5 + (nd A 6 + (nd A 7 + nd A 8))) = 25 ∧ nd A 4 * 4 + (nd A 5 * 5 + (nd A 6 * 6 + (nd A 7 * 7 + nd A 8 * 8))) = 138 := by
  obtain ⟨deg, cnt⟩ := degrees h07 hY A
  have e1 := sum_deg A deg le (fun _ => 1)
  have e2 := sum_deg A deg le (fun h => h)
  rw [Icc48] at e1 e2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at e1
  rw [cnt] at e2
  constructor <;> omega

/-- every pair `(n4, n7)` that is possible with two vertices of degree 8 is in a rectangle of the list -/
def coverM (L : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  (List.range 14).all fun x => (List.range 14).all fun y => Nat.blt (16 + y) (2 * x) || (Nat.blt (7 + x) (2 * y) || L.any (inR x y))

/-- **Not two vertices of degree 8**, from a certificate for three or more and rectangles for exactly two. -/
theorem two_of (h07 : Known) {L : List (ℕ × ℕ × ℕ × ℕ)} (ok : coverM L = true) (three : Shut8 fun _ _ z => 3 ≤ z)
    (two : ∀ r ∈ L, Shut8 fun x y z => ((r.1 ≤ x ∧ x ≤ r.2.1) ∧ (r.2.2.1 ≤ y ∧ y ≤ r.2.2.2)) ∧ z = 2) : Shut8 fun _ _ z => 2 ≤ z := by
  intro Y hY A le q
  by_cases t : 3 ≤ nd A 8
  · exact three Y hY A le t
  have z : nd A 8 = 2 := by omega
  obtain ⟨e1, e2⟩ := counts h07 hY A le
  have c := List.all_eq_true.mp (List.all_eq_true.mp ok (nd A 4) (List.mem_range.mpr (by omega))) (nd A 7) (List.mem_range.mpr (by omega))
  have lt {a b : ℕ} (h : Nat.blt a b = true) : a < b := Nat.ble_eq.mp h
  have be {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h
  rw [Bool.or_eq_true, Bool.or_eq_true] at c
  rcases c with c | c | c
  · have := lt c; omega
  · have := lt c; omega
  · obtain ⟨r, hr, c⟩ := List.any_eq_true.mp c
    unfold inR at c
    simp only [Bool.and_eq_true] at c
    exact two r hr Y hY A le ⟨⟨⟨be c.1, be c.2.1⟩, ⟨be c.2.2.1, be c.2.2.2⟩⟩, z⟩
end T25.C8

namespace T25
open T25.Gen T25.CaseGeometry

/-- What the certificates and the searches have to give. -/
structure Excluded (FL : List ℕ) (S : List (ℕ × ℕ)) (L : List Reg) : Prop where
  /-- certificate: no vertex has degree 9 or more -/
  nine : ∀ Y, minimizes Y → ∀ (A : Faceted Y) (v : Label), (A.atlas.nbr v).card < 9
  /-- certificates: not two vertices of degree 8 -/
  two : C8.Shut8 fun _ _ z => 2 ≤ z
  /-- certificates: one vertex of degree 8, all classes outside the list -/
  cert : C8.Shut8 fun x y z => z = 1 ∧ (x, y) ∉ S
  /-- searches: one vertex of degree 8, a class of the list -/
  eight : ∀ p ∈ S, C8.Shut8 fun x y z => z = 1 ∧ (x, y) = p
  /-- the classes and regions with all degrees at most 7 cover all numbers of vertices -/
  cover : planOK L = true
  /-- in each of them the hull is a row of the list -/
  seven : ∀ r ∈ L, Done FL r.P

/-- **The hull of every minimizer is a row of the list.** -/
theorem hulls_rest {FL : List ℕ} {S : List (ℕ × ℕ)} {L : List Reg} (h07 : Known) (E : Excluded FL S L) : AllRows FL :=
  plan h07 (C8.sdeg ⟨E.nine, E.two, E.cert, E.eight⟩) E.cover E.seven
end T25
#print axioms T25.hulls_rest
