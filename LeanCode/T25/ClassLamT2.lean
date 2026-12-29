import T25.ClassLamD
/-! # The cells of the slices 16 to 23. -/
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
namespace T25.Ref.Lam
theorem hs16 : slK tab 16 = true := by decide +kernel
theorem hs17 : slK tab 17 = true := by decide +kernel
theorem hs18 : slK tab 18 = true := by decide +kernel
theorem hs19 : slK tab 19 = true := by decide +kernel
theorem hs20 : slK tab 20 = true := by decide +kernel
theorem hs21 : slK tab 21 = true := by decide +kernel
theorem hs22 : slK tab 22 = true := by decide +kernel
theorem hs23 : slK tab 23 = true := by decide +kernel
end T25.Ref.Lam
