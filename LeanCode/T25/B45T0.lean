import T25.List35
import T25.List45
import T25.Shlib0e2W

/-! The shell of the table 0 (6066) of the list `T25.List35` from the radius .35 to .45, by three wedges of 120 degrees. -/

namespace T25.B45T0
open T25 T25.Start T25.Ref T25.Ref.Cert T25.List35
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem h0 : Shlib0e2Wa.Has T := by
  intro p hp
  simp only [Shlib0e2Wa.others, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨⟨1, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨2, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨3, by norm_num⟩, by decide +kernel, rfl⟩
/-- **From the radius .35 to .45.** -/
theorem outer (sep : Sep) (h : StepA T 0 (T.R 0)) : StepA T 0 (List45.T.R 0) :=
  StepA.mono (Shlib0e2W.shellD sep (by decide +kernel) rfl h0 (StepA.mono h (by rw [R_eq]; norm_num))) (by rw [List45.R_eq]; norm_num)
end T25.B45T0
#print axioms T25.B45T0.outer
