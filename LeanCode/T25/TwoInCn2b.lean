module

public import T25.TwoInD

/-! Certificate for S15: cells. -/

public section
namespace T25.Two

set_option Elab.async false in
theorem inn_n2_2 : inn.nOk 830 861 891 922 ⟨417, [872], 2252594122048964843750000000000000000000000000000000000000000000000000000000000, 0, []⟩ = true := by decide +kernel

end T25.Two
