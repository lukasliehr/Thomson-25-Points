module

public import T25.TwoInD

/-! Certificate for S15: cells. -/

public section
namespace T25.Two

set_option Elab.async false in
theorem inn_n1_0 : inn.nOk 815 830 815 830 ⟨683, [1054], 0, 0, []⟩ = true := by decide +kernel

set_option Elab.async false in
theorem inn_n1_1 : inn.nOk 815 830 830 861 ⟨565, [1028], 92983508656555118560791015625000000000000000000000000000000000000000000000000, 0, []⟩ = true := by decide +kernel

end T25.Two
