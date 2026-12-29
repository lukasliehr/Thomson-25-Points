module

public import T25.TwoInD

/-! Certificate for S15: cells. -/

public section
namespace T25.Two

set_option Elab.async false in
theorem inn_p2_0 : inn.pOk 861 891 560 630 ⟨1238, [1371], 2869024264731536865234375000000000000000000000000000000000000000000000, 0, []⟩ = true := by decide +kernel

set_option Elab.async false in
theorem inn_p2_1 : inn.pOk 861 891 630 700 ⟨1164, [1306], 1708645350936080627441406250000000000000000000000000000000000000000000, 0, []⟩ = true := by decide +kernel

set_option Elab.async false in
theorem inn_p2_2 : inn.pOk 861 891 700 770 ⟨1080, [1234], 0, 55459723988860603332519531250000000000000000000000000000000000000, []⟩ = true := by decide +kernel

set_option Elab.async false in
theorem inn_p2_3 : inn.pOk 861 891 770 838 ⟨983, [1151], 0, 233948625314236572265625000000000000000000000000000000000000000000, []⟩ = true := by decide +kernel

end T25.Two
