import T25.GenE021
import T25.GenP021a

/-! # Class 021 with one vertex of degree 8: the hull of a minimizer is one of the hulls of the list, or its mirror image -/

set_option Elab.async false
namespace T25.Gen.E021
theorem among (h07 : Known) : Among8 HH nH 0 2 := GenW.among8 h07 search good (C8.P021a.price h07) (price8_zero _ _) (price8_zero _ _) (price8_zero _ _) rfl rfl
end T25.Gen.E021
#print axioms T25.Gen.E021.among
