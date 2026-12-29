module

public import T25.TwoInD

/-! Certificate for S15: cells. -/

public section
namespace T25.Two

set_option Elab.async false in
theorem inn_n3_0 : inn.nOk 861 891 861 891 ⟨417, [648, 764, 880], 1659197301169360656738281250000000000000000000000000000000000000000000000000000, 0, []⟩ = true := by decide +kernel

set_option Elab.async false in
theorem inn_n3_1 : inn.nOk 861 891 891 922 ⟨417, [810], 3225515557463510742187500000000000000000000000000000000000000000000000000000000, 0, []⟩ = true := by decide +kernel

end T25.Two
