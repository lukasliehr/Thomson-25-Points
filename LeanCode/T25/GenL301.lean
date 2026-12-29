import T25.GenE301
import T25.GenP301a
import T25.GenP301b

/-! # Class 301 with one vertex of degree 8: the hull of a minimizer is one of the hulls of the list, or its mirror image -/

set_option Elab.async false
namespace T25.Gen.E301
theorem among (h07 : Known) : Among8 HH nH 3 0 := GenW.among8 h07 search good (C8.P301a.price h07) (C8.P301b.price h07) (price8_zero _ _) (price8_zero _ _) rfl rfl
end T25.Gen.E301
#print axioms T25.Gen.E301.among
