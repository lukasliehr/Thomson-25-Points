import T25.GenE011
import T25.GenP011a

/-! # Class 011 with one vertex of degree 8: the hull of a minimizer is one of the hulls of the list, or its mirror image -/

set_option Elab.async false
namespace T25.Gen.E011
theorem among (h07 : Known) : Among8 HH nH 0 1 := GenW.among8 h07 search good (C8.P011a.price h07) (price8_zero _ _) (price8_zero _ _) (price8_zero _ _) rfl rfl
end T25.Gen.E011
#print axioms T25.Gen.E011.among
