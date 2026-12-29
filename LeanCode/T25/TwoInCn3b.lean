module

public import T25.TwoInD

/-! Certificate for S15: cells. -/

public section
namespace T25.Two

set_option Elab.async false in
theorem inn_n3_2 : inn.nOk 891 922 861 891 ⟨417, [810], 3225515557463512573242187500000000000000000000000000000000000000000000000000000, 0, []⟩ = true := by decide +kernel

set_option Elab.async false in
theorem inn_n3_3 : inn.nOk 891 922 891 922 ⟨417, [738], 4803693426064375610351562500000000000000000000000000000000000000000000000000000, 0, []⟩ = true := by decide +kernel

end T25.Two
