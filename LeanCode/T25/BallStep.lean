import T25.BallStepK
import T25.BallOne

/-! # A ball that is led into a smaller ball by one region with the same centre -/

namespace T25.Ref.Cell.One1
open Finset CAP T25.Pd
variable {c : ℕ} {Y : Config}

/-- **The step**: after a rotation the stationary configuration lies in the smaller ball. -/
theorem one_step {R : Rg} {q ta t la c' q' : ℕ} (hR : RegSound R) (h : stpK R c q ta t la c' q' = true) (S : Stat Y)
    (hm : mass (Y - rc c) ≤ (q : ℝ) / 2 ^ 40) : ∃ Q : V ≃ₗᵢ[ℝ] V, Stat (Q ∘ Y) ∧ mass (Q ∘ Y - rc c') ≤ (q' : ℝ) / 2 ^ 40 := by
  obtain ⟨Q, g, m⟩ := align_any (X := rc c) S.n
  have h := (bt h).2
  rw [envK_eq] at h
  obtain ⟨_, _, _, _, _, hn, _⟩ := asm_sound c (bt h).2
  have B : InB c q (Q ∘ Y) := by unfold InB; rw [ball_norm]; exact m.trans hm
  have r := (nxt_sound (noT_in q _ _) B (stat_map S Q) hR B (slabs hn g) h).2
  refine ⟨Q, stat_map S Q, ?_⟩
  have r : InB c' q' (Q ∘ Y) := r
  unfold InB at r
  rwa [ball_norm] at r
end T25.Ref.Cell.One1
#print axioms T25.Ref.Cell.One1.one_step
