import T25.RefData

/-! Certificate C01 of the blueprint, kernel check: second derivatives of the energy on the box of `Critical`, rows 19 to 21. (Without Mathlib.) -/

namespace T25.Ref
set_option maxRecDepth 100000
theorem hess19 : hessRow 19 = true := by decide +kernel
theorem hess20 : hessRow 20 = true := by decide +kernel
theorem hess21 : hessRow 21 = true := by decide +kernel
end T25.Ref
