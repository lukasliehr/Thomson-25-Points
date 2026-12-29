import T25.RefData

/-! Certificate C01 of the blueprint, kernel check: second derivatives of the energy on the box of `Critical`, rows 10 to 14. (Without Mathlib.) -/

namespace T25.Ref
set_option maxRecDepth 100000
theorem hess10 : hessRow 10 = true := by decide +kernel
theorem hess11 : hessRow 11 = true := by decide +kernel
theorem hess12 : hessRow 12 = true := by decide +kernel
theorem hess13 : hessRow 13 = true := by decide +kernel
theorem hess14 : hessRow 14 = true := by decide +kernel
end T25.Ref
