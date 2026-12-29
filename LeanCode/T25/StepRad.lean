import T25.CpShell

/-! The step statements of a list do not depend on the common radius: a piece proved for a list whose radii are all equal holds for the same tables with any other common radius. -/

namespace T25.Start
variable {n : ℕ} {T : Tabs n} {t : Fin n}

/-- **The same tables with other radii**: only the differences of the squares of the radii matter. -/
theorem StepA.radii {T' : Tabs n} (hD : T'.D = T.D) {k : ℝ} (hr : ∀ s, T'.R s = T.R s + k) {ρ : ℝ} (h : StepA T t ρ) : StepA T' t ρ := fun p cr Y hY hm hn => by
  have hX : T'.X = T.X := by funext s; unfold Tabs.X; rw [hD]
  refine h p cr Y hY (by rw [← hX]; exact hm) fun s σ Q => ?_
  have := hn s σ Q
  rw [hX, hr, hr] at this; linarith

/-- The special case of one common radius in each list. -/
theorem StepA.common {T' : Tabs n} (hD : T'.D = T.D) {a b : ℕ} (ha : ∀ s, T.r s = a) (hb : ∀ s, T'.r s = b) {ρ : ℝ} (h : StepA T t ρ) : StepA T' t ρ :=
  h.radii hD (k := ((b : ℝ) / 100000) ^ 2 - ((a : ℝ) / 100000) ^ 2) fun s => by unfold Tabs.R; rw [ha, hb]; ring
end T25.Start
#print axioms T25.Start.StepA.common
