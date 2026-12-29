import T25.List35
import T25.FL25
import T25.HullParts
import T25.KnownAll

/-! # The main theorem from the statements that are still open

`Rest25` is the exact list: the searches of the 52 + 31 classes, the search trees of the hulls h0 .. h247, the four balls of radius .35. Everything else is proved. -/
namespace T25
open T25.Start T25.Tab T25.Gen

/-- **The open statements.** -/
structure Rest25 : Prop where
  /-- searches: every hull of a minimizer with degrees 4 to 7 in one of the 52 classes `(n4, n7)` of `S7` is one of h0 .. h247 -/
  seven : ∀ p ∈ S7, Done FL25 fun x y => x = p.1 ∧ y = p.2
  /-- searches: the 31 classes with one vertex of degree 8 are impossible -/
  eight : ∀ p ∈ S8, C8.Shut8 fun x y z => z = 1 ∧ (x, y) = p
  /-- search trees: a minimizer with one of these hulls is near one of the four tables (or the hull is impossible) -/
  tree : ∀ r ∈ FL25, Valley List35.TT r
  /-- the ball of the table 6066 -/
  b6066 : StepA List35.T 0 (List35.T.R 0)
  /-- the ball of the table 429 -/
  b429 : StepA List35.T 1 (List35.T.R 1)
  /-- the ball of the table 9050 -/
  b9050 : StepA List35.T 2 (List35.T.R 2)
  /-- the ball of the optimum -/
  bX : StepA List35.T 3 (List35.T.R 3)

/-- **The main theorem from the open statements.** -/
theorem thomson25_of_left (H : Rest25) : Thm25 :=
  thomson25_of_tabsN List35.T known (fun kn => hulls_of_searches kn H.seven H.eight) (fun _ r hr => List35.near (H.tree r hr)) fun _ t => by
    obtain ⟨t, ht⟩ := t
    interval_cases t
    · exact H.b6066.toN
    · exact H.b429.toN
    · exact H.b9050.toN
    · exact H.bX.toN
end T25
#print axioms T25.thomson25_of_left
