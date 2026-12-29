import T25.List35
import T25.List45
import T25.Shlib7162e2A
import T25.Shlib7162e2B2

/-! The shells of the table 2 of the list `T25.List35` beyond the radius .35. -/

namespace T25.B45T2
open T25 T25.Start T25.Ref T25.Ref.Cert T25.List35
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem h0 : Shlib7162e2A.Has T := by
  intro p hp
  simp only [Shlib7162e2A.others, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨⟨0, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨1, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨2, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨3, by norm_num⟩, by decide +kernel, rfl⟩
theorem p0 (sep : Sep) (h : StepA T 2 (T.R 2)) : StepA T 2 ((167773 : ℕ) / 2 ^ 20) :=
  Shlib7162e2A.shellD sep (by decide +kernel) rfl (h0) (StepA.mono h (by rw [R_eq]; norm_num))
theorem h1 : Shlib7162e2B2.Has T := by
  intro p hp
  simp only [Shlib7162e2B2.others, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨⟨0, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨1, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨2, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨3, by norm_num⟩, by decide +kernel, rfl⟩
theorem p1 (sep : Sep) (h : StepA T 2 (T.R 2)) : StepA T 2 ((212337 : ℕ) / 2 ^ 20) :=
  Shlib7162e2B2.shellD sep (by decide +kernel) rfl (h1) (StepA.mono (p0 sep h) (by norm_num))
/-- **From the radius .35 to .45.** -/
theorem outer (sep : Sep) (h : StepA T 2 (T.R 2)) : StepA T 2 (List45.T.R 2) := StepA.mono (p1 sep h) (by rw [List45.R_eq]; norm_num)
end T25.B45T2
#print axioms T25.B45T2.outer
