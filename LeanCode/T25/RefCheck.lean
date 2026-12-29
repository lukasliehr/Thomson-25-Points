import T25.RefCheckU
import T25.RefCheckV
import T25.RefCheckW
import T25.RefCheckX
import T25.RefCheckY
import T25.RefCheckM
import T25.RefCheckD
import T25.RefCheckP
import T25.Mask

/-! Certificate C01 of the blueprint: the kernel checks for the reference configuration. -/

namespace T25.Ref
set_option maxRecDepth 100000

theorem hess_ok : ∀ k : Fin 24, hessRow k = true := by
  intro k; fin_cases k
  exacts [hess0, hess1, hess2, hess3, hess4, hess5, hess6, hess7, hess8, hess9, hess10, hess11, hess12, hess13, hess14, hess15, hess16, hess17, hess18, hess19, hess20, hess21, hess22, hess23]
theorem isEdge_row : ∀ i j : Fin 25, isEdge i j = CaseGeometry.adjacent refRow i j := by decide +kernel
theorem refRow_symm : ∀ i j : Fin 25, CaseGeometry.adjacent refRow i j = CaseGeometry.adjacent refRow j i := by decide +kernel
theorem refRow_diag : ∀ i : Fin 25, CaseGeometry.adjacent refRow i i = false := by decide +kernel
theorem isEdge_card : (Finset.univ.filter fun p : Fin 25 × Fin 25 => p.1 < p.2 ∧ isEdge p.1 p.2 = true).card = 68 := by
  decide +kernel

end T25.Ref
