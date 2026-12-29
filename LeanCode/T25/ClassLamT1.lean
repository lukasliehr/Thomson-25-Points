import T25.ClassLamD
/-! # The cells of the slices 8 to 15. -/
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
namespace T25.Ref.Lam
theorem hs8 : slK tab 8 = true := by decide +kernel
theorem hs9 : slK tab 9 = true := by decide +kernel
theorem hs10 : slK tab 10 = true := by decide +kernel
theorem hs11 : slK tab 11 = true := by decide +kernel
theorem hs12 : slK tab 12 = true := by decide +kernel
theorem hs13 : slK tab 13 = true := by decide +kernel
theorem hs14 : slK tab 14 = true := by decide +kernel
theorem hs15 : slK tab 15 = true := by decide +kernel
end T25.Ref.Lam
