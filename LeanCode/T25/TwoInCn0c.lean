module

public import T25.TwoInD

/-! Certificate for S15: cells. -/

public section
namespace T25.Two

set_option Elab.async false in
theorem inn_n0_4 : inn.nOk 800 815 891 922 ⟨417, [925], 1875491548073403625488281250000000000000000000000000000000000000000000000000000, 0, []⟩ = true := by decide +kernel

end T25.Two
