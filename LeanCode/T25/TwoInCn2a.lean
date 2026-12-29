module

public import T25.TwoInD

/-! Certificate for S15: cells. -/

public section
namespace T25.Two

set_option Elab.async false in
theorem inn_n2_0 : inn.nOk 830 861 830 861 ⟨445, [1001], 249870628758687782287597656250000000000000000000000000000000000000000000000000, 0, []⟩ = true := by decide +kernel

set_option Elab.async false in
theorem inn_n2_1 : inn.nOk 830 861 861 891 ⟨417, [941], 871766399299621734619140625000000000000000000000000000000000000000000000000000, 0, []⟩ = true := by decide +kernel

end T25.Two
