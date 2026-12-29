import T25.GenE201
import T25.GenP201a

/-! # Class 201 with one vertex of degree 8: the hull of a minimizer is one of the hulls of the list, or its mirror image -/

set_option Elab.async false
namespace T25.Gen.E201
theorem among (h07 : Known) : Among8 HH nH 2 0 := GenW.among8 h07 search good (C8.P201a.price h07) (price8_zero _ _) (price8_zero _ _) (price8_zero _ _) rfl rfl
end T25.Gen.E201
#print axioms T25.Gen.E201.among
