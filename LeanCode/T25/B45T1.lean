import T25.List35
import T25.List45
import T25.Shlib3582e2C2
import T25.Shlib3582e2C4
import T25.Shlib3582e2H

/-! The shells of the table 1 of the list `T25.List35` beyond the radius .35. -/

namespace T25.B45T1
open T25 T25.Start T25.Ref T25.Ref.Cert T25.List35
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem h0 : Shlib3582e2C2.Has T := by
  intro p hp
  simp only [Shlib3582e2C2.others, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨⟨0, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨1, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨2, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨3, by norm_num⟩, by decide +kernel, rfl⟩
theorem p0 (sep : Sep) (h : StepA T 1 (T.R 1)) : StepA T 1 ((147456 : ℕ) / 2 ^ 20) :=
  Shlib3582e2C2.shellD sep (by decide +kernel) rfl (h0) (StepA.mono h (by rw [R_eq]; norm_num))
theorem h1 : Shlib3582e2C4.Has T := by
  intro p hp
  simp only [Shlib3582e2C4.others, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨⟨0, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨1, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨2, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨3, by norm_num⟩, by decide +kernel, rfl⟩
theorem p1 (sep : Sep) (h : StepA T 1 (T.R 1)) : StepA T 1 ((167773 : ℕ) / 2 ^ 20) :=
  Shlib3582e2C4.shellD sep (by decide +kernel) rfl (h1) (StepA.mono (p0 sep h) (by norm_num))
theorem h2 : Shlib3582e2Ha.Has T := by
  intro p hp
  simp only [Shlib3582e2Ha.others, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨⟨0, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨2, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨3, by norm_num⟩, by decide +kernel, rfl⟩
theorem p2 (sep : Sep) (h : StepA T 1 (T.R 1)) : StepA T 1 ((212337 : ℕ) / 2 ^ 20) :=
  Shlib3582e2H.shellD sep (by decide +kernel) rfl (h2) (StepA.mono (p1 sep h) (by norm_num))
/-- **From the radius .35 to .45.** -/
theorem outer (sep : Sep) (h : StepA T 1 (T.R 1)) : StepA T 1 (List45.T.R 1) := StepA.mono (p2 sep h) (by rw [List45.R_eq]; norm_num)
end T25.B45T1
#print axioms T25.B45T1.outer
