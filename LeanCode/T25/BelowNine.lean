import T25.EightN10
import T25.EightN9a
import T25.EightN9b
import T25.EightN9c

/-! # Every hull degree of a minimizer is at most 8 -/
namespace T25.C8
theorem nd_le {Y : Config} (A : CaseGeometry.Faceted Y) (h : ℕ) : nd A h ≤ 25 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin 25)
theorem below_nine (h07 : Known) : ∀ Y, minimizes Y → ∀ (A : CaseGeometry.Faceted Y) (v : Label), (A.atlas.nbr v).card < 9 :=
  below9 (Q := fun _ _ => True) (N10.top h07) (N10.pair h07) (fun Y hY A le one _ =>
    (((N9a.top h07).or (N9b.top h07)).or (N9c.top h07)) Y hY A le one (by have := nd_le A 4; have := nd_le A 7; omega)) fun _ _ => trivial
end T25.C8
#print axioms T25.C8.below_nine
