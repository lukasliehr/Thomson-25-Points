module

public import T25.TwoInD

/-! Certificate for S15: cells. -/

public section
namespace T25.Two

set_option Elab.async false in
theorem inn_p1_0 : inn.pOk 830 861 560 630 ⟨1284, [1413], 1915744187036079406738281250000000000000000000000000000000000000000000, 0, []⟩ = true := by decide +kernel

set_option Elab.async false in
theorem inn_p1_1 : inn.pOk 830 861 630 700 ⟨1212, [1350], 1524090294112525024414062500000000000000000000000000000000000000000000, 0, []⟩ = true := by decide +kernel

set_option Elab.async false in
theorem inn_p1_2 : inn.pOk 830 861 700 770 ⟨1130, [1279], 260955449416442298889160156250000000000000000000000000000000000000000, 0, []⟩ = true := by decide +kernel

set_option Elab.async false in
theorem inn_p1_3 : inn.pOk 830 861 770 838 ⟨1035, [1198], 0, 139623669037536926269531250000000000000000000000000000000000000000, []⟩ = true := by decide +kernel

end T25.Two
