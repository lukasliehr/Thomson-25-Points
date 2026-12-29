import T25.List35
import T25.ShellTwo
import T25.ShellLeaf
import T25.Shlib3582e2Kr
import T25.Shlib3582b3r
import T25.Shlib3582e2zr
import T25.Shlib3582e2wr
import T25.Shlib3582e2vr

/-! The ball of the table 1 of the list `T25.List35`. -/

namespace T25.B35T1
open T25 T25.Start T25.Ref T25.Ref.Cert T25.List35
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem h0 : Shlib3582e2Kr.Has T := by
  intro p hp
  simp only [Shlib3582e2Kr.others, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨⟨0, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨1, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨2, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨3, by norm_num⟩, by decide +kernel, rfl⟩
theorem p0 (sep : Sep) : StepA T 1 ((41944 : ℕ) / 2 ^ 20) :=
  Shlib3582e2Kr.shellD sep (by decide +kernel) rfl (h0)
theorem h1 : Shlib3582b3r.Has T := by
  intro p hp
  simp only [Shlib3582b3r.others, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨⟨0, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨1, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨2, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨3, by norm_num⟩, by decide +kernel, rfl⟩
theorem p1 (sep : Sep) : StepA T 1 ((65536 : ℕ) / 2 ^ 20) :=
  Shlib3582b3r.shellD sep (by decide +kernel) rfl (h1) (StepA.mono (p0 sep) (by norm_num))
theorem h2 : Shlib3582e2zr.Has T := by
  intro p hp
  simp only [Shlib3582e2zr.others, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨⟨0, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨1, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨2, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨3, by norm_num⟩, by decide +kernel, rfl⟩
theorem p2 (sep : Sep) : StepA T 1 ((94372 : ℕ) / 2 ^ 20) :=
  Shlib3582e2zr.shellD sep (by decide +kernel) rfl (h2) (StepA.mono (p1 sep) (by norm_num))
theorem h3 : Shlib3582e2wr.Has T := by
  intro p hp
  simp only [Shlib3582e2wr.others, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨⟨0, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨1, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨2, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨3, by norm_num⟩, by decide +kernel, rfl⟩
theorem p3 (sep : Sep) : StepA T 1 ((110756 : ℕ) / 2 ^ 20) :=
  Shlib3582e2wr.shellD sep (by decide +kernel) rfl (h3) (StepA.mono (p2 sep) (by norm_num))
theorem h4 : Shlib3582e2vr.Has T := by
  intro p hp
  simp only [Shlib3582e2vr.others, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨⟨0, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨1, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨2, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨3, by norm_num⟩, by decide +kernel, rfl⟩
theorem p4 (sep : Sep) : StepA T 1 ((128451 : ℕ) / 2 ^ 20) :=
  Shlib3582e2vr.shellD sep (by decide +kernel) rfl (h4) (StepA.mono (p3 sep) (by norm_num))
/-- **The ball of radius .35.** -/
theorem ball (sep : Sep) : StepA T 1 (T.R 1) := StepA.mono (p4 sep) (by rw [R_eq]; norm_num)
end T25.B35T1
#print axioms T25.B35T1.ball
