import T25.GenE611
import T25.GenP611a
import T25.GenP611b

/-! # Class 611 with one vertex of degree 8: the hull of a minimizer is one of the hulls of the list, or its mirror image -/

set_option Elab.async false
namespace T25.Gen.E611
theorem among (h07 : Known) : Among8 HH nH 6 1 := GenW.among8 h07 search good (C8.P611a.price h07) (C8.P611b.price h07) (price8_zero _ _) (price8_zero _ _) rfl rfl
end T25.Gen.E611
#print axioms T25.Gen.E611.among
