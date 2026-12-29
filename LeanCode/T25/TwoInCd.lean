module

public import T25.TwoInD

/-! Certificate for S15. -/

public section
namespace T25.Two

set_option Elab.async false in
theorem inn_g : innG.ok inn.gOk 560 838 0 1 = true := by decide +kernel

end T25.Two
