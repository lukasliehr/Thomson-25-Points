import T25.RefData

/-! Certificate C01 of the blueprint, kernel check: second derivatives of the energy on the box of `Critical`, rows 15 to 18. (Without Mathlib.) -/

namespace T25.Ref
set_option maxRecDepth 100000
theorem hess15 : hessRow 15 = true := by decide +kernel
theorem hess16 : hessRow 16 = true := by decide +kernel
theorem hess17 : hessRow 17 = true := by decide +kernel
theorem hess18 : hessRow 18 = true := by decide +kernel
end T25.Ref
