import T25.GenE121
import T25.GenP121a
import T25.GenP121b
import T25.GenP121c

/-! # Class 121 with one vertex of degree 8: the hull of a minimizer is one of the hulls of the list, or its mirror image -/

set_option Elab.async false
namespace T25.Gen.E121
theorem among (h07 : Known) : Among8 HH nH 1 2 := GenW.among8 h07 search good (C8.P121a.price h07) (C8.P121b.price h07) (C8.P121c.price h07) (price8_zero _ _) rfl rfl
end T25.Gen.E121
#print axioms T25.Gen.E121.among
