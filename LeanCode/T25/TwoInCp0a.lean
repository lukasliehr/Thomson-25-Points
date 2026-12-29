module

public import T25.TwoInD

/-! Certificate for S15: cells. -/

public section
namespace T25.Two

set_option Elab.async false in
theorem inn_p0_0 : inn.pOk 800 830 560 630 ⟨1326, [1449], 1790954603495140380859375000000000000000000000000000000000000000000000, 0, []⟩ = true := by decide +kernel

set_option Elab.async false in
theorem inn_p0_1 : inn.pOk 800 830 630 700 ⟨1256, [1388], 1397376267409694519042968750000000000000000000000000000000000000000000, 0, []⟩ = true := by decide +kernel

set_option Elab.async false in
theorem inn_p0_2 : inn.pOk 800 830 700 770 ⟨1176, [1318], 663518683910880966186523437500000000000000000000000000000000000000000, 0, []⟩ = true := by decide +kernel

set_option Elab.async false in
theorem inn_p0_3 : inn.pOk 800 830 770 838 ⟨1083, [1239], 0, 65386551266426055908203125000000000000000000000000000000000000000, []⟩ = true := by decide +kernel

end T25.Two
