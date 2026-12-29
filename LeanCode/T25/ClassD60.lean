import T25.ClassGlue
import T25.GenC60
import T25.HullCert9K60X

/-! # The searched class 60: every hull of the list is excluded. Number of hulls treated: 6 by a table with nine labels. -/
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T25.ClassD60
open T25.Gen
/-- **The class with six vertices of degree 4 and nineteen of degree 6**: no minimizer has a hull of this class. -/
theorem done (h07 : Known) : Done [] fun x y => x = 6 ∧ y = 0 :=
  (Gen.C60.among h07).done h07 fun k hk => .inr (blkNone (Nine.K60.nine h07) (by decide +kernel) k hk)
end T25.ClassD60
#print axioms T25.ClassD60.done
