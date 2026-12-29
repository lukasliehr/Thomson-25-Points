import T25.TwoStep
import T25.TwoS10
import T25.TwoSupport
import T25.TwoNB0
import T25.TwoNB1

/-! S19: the cap height 0.80, from the energy with three marks in the supporting plane of least height. -/
noncomputable section
namespace T25.Two
open Finset
open scoped RealInnerProductSpace

theorem sB1 : stepOK nodeB1 nodeB0 (57/100) (57/100) (8549/500000) (225835913568208 / 2^60) (5325) 1024 951 (13841) 1024 951 = true := by
  decide +kernel

theorem s19 (h7 : S07) : S19 := by
  intro Y hY
  by_contra no
  obtain ⟨hU, sp⟩ := h7 Y hY
  have sep : ∀ i j, i ≠ j → ((57/100 : ℚ) : ℝ) ≤ ‖Y i - Y j‖ := fun i j h => by
    have := (sp i j h).le; rw [chord] at this; push_cast; norm_num at this ⊢; exact this
  obtain ⟨n, H, hn, h0, h1, top, a, inj, ha⟩ := least_support (by norm_num) (s10 Y hY.1 hU.le) no
  have side : ∀ j, ((57/100 : ℚ) : ℝ) ≤ ‖Y (a j) - Y (a (j+1))‖ := fun j =>
    sep _ _ (inj.ne ((by decide : ∀ j : Fin 3, j ≠ j + 1) j))
  refine step hY hU.le sep hn a inj top ha side (.of nodeB1_ok) (.of nodeB0_ok) nodeB1_side nodeB0_side sB1 ?_ ?_
  · rw [show nodeB0.h = 1081 from rfl, show nodeB0.N = 1369 from rfl]; norm_num at h0 ⊢; linarith
  · rw [show nodeB1.h = 336 from rfl, show nodeB1.N = 420 from rfl]; norm_num at h1 ⊢; linarith

end T25.Two
