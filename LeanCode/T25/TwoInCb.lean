module

public import T25.TwoInD

/-! Certificate for S15. -/

public section
namespace T25.Two

set_option Elab.async false in
theorem inn_free : freeOk innD = true := by decide +kernel

end T25.Two
