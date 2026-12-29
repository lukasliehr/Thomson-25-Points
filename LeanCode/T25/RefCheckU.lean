import T25.RefData

/-! Certificate C01 of the blueprint, kernel check: second derivatives of the energy on the box of `Critical`, rows 0 to 9. (Without Mathlib.) -/

namespace T25.Ref
set_option maxRecDepth 100000
theorem flag_ok : flagCheck = true := by decide +kernel
theorem hess0 : hessRow 0 = true := by decide +kernel
theorem hess1 : hessRow 1 = true := by decide +kernel
theorem hess2 : hessRow 2 = true := by decide +kernel
theorem hess3 : hessRow 3 = true := by decide +kernel
theorem hess4 : hessRow 4 = true := by decide +kernel
theorem hess5 : hessRow 5 = true := by decide +kernel
theorem hess6 : hessRow 6 = true := by decide +kernel
theorem hess7 : hessRow 7 = true := by decide +kernel
theorem hess8 : hessRow 8 = true := by decide +kernel
theorem hess9 : hessRow 9 = true := by decide +kernel
end T25.Ref
