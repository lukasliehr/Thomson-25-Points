import T25.ClassGlue
import T25.GenC05
import T25.HullCert9K05X

/-! # The searched class 05: every hull of the list is excluded. Number of hulls treated: 480 by a table with nine labels. -/
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T25.ClassD05
open T25.Gen
/-- **The class with no vertex of degree 4, five of degree 7, seventeen of degree 5 and three of degree 6**: no minimizer has a hull of this class. -/
theorem done (h07 : Known) : Done [] fun x y => x = 0 ∧ y = 5 :=
  (Gen.C05.among h07).done h07 fun k hk => .inr (blkNone (Nine.K05.nine h07) (by decide +kernel) k hk)
end T25.ClassD05
#print axioms T25.ClassD05.done
