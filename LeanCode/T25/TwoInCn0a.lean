module

public import T25.TwoInD

/-! Certificate for S15: cells. -/

public section
namespace T25.Two

set_option Elab.async false in
theorem inn_n0_0 : inn.nOk 800 815 800 815 ⟨770, [1102], 0, 0, []⟩ = true := by decide +kernel

set_option Elab.async false in
theorem inn_n0_1 : inn.nOk 800 815 815 830 ⟨727, [1078], 0, 0, []⟩ = true := by decide +kernel

end T25.Two
