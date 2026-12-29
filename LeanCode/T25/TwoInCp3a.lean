module

public import T25.TwoInD

/-! Certificate for S15: cells. -/

public section
namespace T25.Two

set_option Elab.async false in
theorem inn_p3_0 : inn.pOk 891 922 560 630 ⟨1182, [1325], 3375975841884315185546875000000000000000000000000000000000000000000000, 0, []⟩ = true := by decide +kernel

set_option Elab.async false in
theorem inn_p3_1 : inn.pOk 891 922 630 700 ⟨1106, [1258], 764059410592374877929687500000000000000000000000000000000000000000000, 0, []⟩ = true := by decide +kernel

set_option Elab.async false in
theorem inn_p3_2 : inn.pOk 891 922 700 770 ⟨1019, [1184], 0, 229623732169282867431640625000000000000000000000000000000000000000, []⟩ = true := by decide +kernel

set_option Elab.async false in
theorem inn_p3_3 : inn.pOk 891 922 770 838 ⟨920, [1099], 0, 327691505267509460449218750000000000000000000000000000000000000000, []⟩ = true := by decide +kernel

end T25.Two
