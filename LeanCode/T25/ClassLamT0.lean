import T25.ClassLamD
/-! # The cells of the slices 0 to 7. -/
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
namespace T25.Ref.Lam
theorem hs0 : slK tab 0 = true := by decide +kernel
theorem hs1 : slK tab 1 = true := by decide +kernel
theorem hs2 : slK tab 2 = true := by decide +kernel
theorem hs3 : slK tab 3 = true := by decide +kernel
theorem hs4 : slK tab 4 = true := by decide +kernel
theorem hs5 : slK tab 5 = true := by decide +kernel
theorem hs6 : slK tab 6 = true := by decide +kernel
theorem hs7 : slK tab 7 = true := by decide +kernel
end T25.Ref.Lam
