import T25.RefData

/-! Certificate C01 of the blueprint, kernel check: second derivatives of the energy on the box of `Critical`, rows 22 to 23. (Without Mathlib.) -/

namespace T25.Ref
set_option maxRecDepth 100000
theorem hess22 : hessRow 22 = true := by decide +kernel
theorem hess23 : hessRow 23 = true := by decide +kernel
end T25.Ref
