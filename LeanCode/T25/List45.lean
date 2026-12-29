import T25.List45Link
import T25.BallNear
import T25.CpShell

/-! # The list of the ball part: the four critical tables with the radius .45

The tables are given by their coordinates only (`dX`), so this file does not depend on any comparison. Order: 0 = 6066, 1 = 429, 2 = 9050, 3 = the optimum. -/
namespace T25.List45
open T25 T25.Start T25.Ref T25.Ref.Cert T25.Tab
set_option maxRecDepth 200000

noncomputable def x : ℕ → ℕ
  | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3
theorem unit : ∀ t < 4, ∀ i : Fin 25, unitOk (dX (x t)) i = true := by
  intro t ht
  interval_cases t <;> decide +kernel
/-- **The tables of the ball part.** -/
noncomputable def T : Tabs 4 := ⟨fun t => dX (x t), fun _ => 45000, fun t => unit t t.isLt⟩

theorem R_eq (t : Fin 4) : T.R t = ((2025 : ℕ) : ℝ) / 10000 := by unfold Tabs.R; norm_num [T]
/-- A bound of the search tree leads into the ball. -/
theorem link (t : Fin 4) : Linked TT t (T.X t) (T.R t) := by
  rw [R_eq]
  obtain ⟨t, ht⟩ := t
  have h := linked (k := t) (by exact ht)
  interval_cases t <;> exact h
/-- A hull with a search tree leads into the balls. -/
theorem near {r : ℕ} (v : Valley TT r) : SNear (Glue.Balls T.X T.R) r := snear_of_valley v rfl link
end T25.List45
#print axioms T25.List45.near
