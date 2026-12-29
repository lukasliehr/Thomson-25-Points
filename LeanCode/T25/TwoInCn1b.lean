module

public import T25.TwoInD

/-! Certificate for S15: cells. -/

public section
namespace T25.Two

set_option Elab.async false in
theorem inn_n1_2 : inn.nOk 815 830 861 891 ⟨417, [968], 648487581196079711914062500000000000000000000000000000000000000000000000000000, 0, []⟩ = true := by decide +kernel

set_option Elab.async false in
theorem inn_n1_3 : inn.nOk 815 830 891 922 ⟨417, [900], 1886695007555474853515625000000000000000000000000000000000000000000000000000000, 0, []⟩ = true := by decide +kernel

end T25.Two
