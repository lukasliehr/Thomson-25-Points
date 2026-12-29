import T25.GenE131
import T25.GenP131a
import T25.GenP131b

/-! # Class 131 with one vertex of degree 8: the hull of a minimizer is one of the hulls of the list, or its mirror image -/

set_option Elab.async false
namespace T25.Gen.E131
theorem among (h07 : Known) : Among8 HH nH 1 3 := GenW.among8 h07 search good (C8.P131a.price h07) (C8.P131b.price h07) (price8_zero _ _) (price8_zero _ _) rfl rfl
end T25.Gen.E131
#print axioms T25.Gen.E131.among
