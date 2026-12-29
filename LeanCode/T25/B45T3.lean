import T25.List35
import T25.List45
import T25.Shlib10740e2A2
import T25.Shlib10740e2H

/-! The shells of the table 3 (the optimum) of the list `T25.List35` from the radius .35 to .45: one comparison up to .40, then two half planes. -/

namespace T25.B45T3
open T25 T25.Start T25.Ref T25.Ref.Cert T25.List35
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem h0 : Shlib10740e2A2.Has T := by
  intro p hp
  simp only [Shlib10740e2A2.others, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨⟨0, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨1, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨2, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨3, by norm_num⟩, by decide +kernel, rfl⟩
theorem p0 (sep : Sep) (h : StepA T 3 (T.R 3)) : StepA T 3 ((167773 : ℕ) / 2 ^ 20) :=
  Shlib10740e2A2.shellD sep (by decide +kernel) rfl h0 (StepA.mono h (by rw [R_eq]; norm_num))
theorem h1 : Shlib10740e2Ha.Has T := by
  intro p hp
  simp only [Shlib10740e2Ha.others, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨⟨0, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨1, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨2, by norm_num⟩, by decide +kernel, rfl⟩
/-- **From the radius .35 to .45.** -/
theorem outer (sep : Sep) (h : StepA T 3 (T.R 3)) : StepA T 3 (List45.T.R 3) :=
  StepA.mono (Shlib10740e2H.shellD sep (by decide +kernel) rfl h1 (StepA.mono (p0 sep h) (by norm_num))) (by rw [List45.R_eq]; norm_num)
end T25.B45T3
#print axioms T25.B45T3.outer
