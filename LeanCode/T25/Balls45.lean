import T25.Main45
import T25.B35T0
import T25.B35T1
import T25.B35T3
import T25.B45T0
import T25.B45T1
import T25.B45T2
import T25.B45T3

/-! Balls and shells of the four tables: the fields `b6066 b429 bX s6066 s429 s9050 sX` of `T25.Rest45`. -/

namespace T25.Balls45
open T25 T25.Start T25.Ref T25.Ref.Cert T25.Tab T25.Gen
theorem b6066 : StepA List35.T 0 (List35.T.R 0) := B35T0.ball sep
theorem b429 : StepA List35.T 1 (List35.T.R 1) := B35T1.ball sep
theorem bX : StepA List35.T 3 (List35.T.R 3) := B35T3.ball sep
theorem s6066 : StepA List35.T 0 (List35.T.R 0) → StepA List35.T 0 (List45.T.R 0) := B45T0.outer sep
theorem s429 : StepA List35.T 1 (List35.T.R 1) → StepA List35.T 1 (List45.T.R 1) := B45T1.outer sep
theorem s9050 : StepA List35.T 2 (List35.T.R 2) → StepA List35.T 2 (List45.T.R 2) := B45T2.outer sep
theorem sX : StepA List35.T 3 (List35.T.R 3) → StepA List35.T 3 (List45.T.R 3) := B45T3.outer sep
/-- What is left of the theorem when balls and shells are done: the searches and the search trees. -/
theorem main (seven : ∀ p ∈ S7, Done FL25 fun x y => x = p.1 ∧ y = p.2) (eight : ∀ p ∈ S8, C8.Shut8 fun x y z => z = 1 ∧ (x, y) = p)
    (tree : ∀ r ∈ FL25, Valley List45.TT r) : Thm25 :=
  thomson25_of_left45 ⟨seven, eight, tree, b6066, b429, bX, s6066, s429, s9050, sX⟩
end T25.Balls45
#print axioms T25.Balls45.b6066
#print axioms T25.Balls45.b429
#print axioms T25.Balls45.bX
#print axioms T25.Balls45.s6066
#print axioms T25.Balls45.s429
#print axioms T25.Balls45.s9050
#print axioms T25.Balls45.sX
#print axioms T25.Balls45.main
