module

public import T25.TwoInD

/-! Certificate for S15: cells. -/

public section
namespace T25.Two

set_option Elab.async false in
theorem inn_n0_2 : inn.nOk 800 815 830 861 ⟨610, [1052], 156753030433945236206054687500000000000000000000000000000000000000000000000000, 0, []⟩ = true := by decide +kernel

set_option Elab.async false in
theorem inn_n0_3 : inn.nOk 800 815 861 891 ⟨417, [993], 691287163133459320068359375000000000000000000000000000000000000000000000000000, 0, []⟩ = true := by decide +kernel

end T25.Two
