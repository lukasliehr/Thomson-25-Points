import T25.List35
import T25.ShellTwo
import T25.ShellLeaf
import T25.Shlib0k4
import T25.Shlib0e2p3
import T25.Shlib0e2q
import T25.Shlib0e2n
import T25.Shlib0e2m

/-! The ball of the table 0 of the list `T25.List35`. -/

namespace T25.B35T0
open T25 T25.Start T25.Ref T25.Ref.Cert T25.List35
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem h0 : Shlib0k4.Has T := by
  intro p hp
  simp only [Shlib0k4.others, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨⟨1, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨2, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨3, by norm_num⟩, by decide +kernel, rfl⟩
theorem p0 (sep : Sep) : StepA T 0 ((46243 : ℕ) / 2 ^ 20) :=
  Shlib0k4.shellD sep (by decide +kernel) rfl (h0)
theorem h1 : Shlib0e2p3.Has T := by
  intro p hp
  simp only [Shlib0e2p3.others, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨⟨1, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨2, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨3, by norm_num⟩, by decide +kernel, rfl⟩
theorem p1 (sep : Sep) : StepA T 0 ((70884 : ℕ) / 2 ^ 20) :=
  Shlib0e2p3.shellD sep (by decide +kernel) rfl (h1) (StepA.mono (p0 sep) (by norm_num))
theorem h2 : Shlib0e2q.Has T := by
  intro p hp
  simp only [Shlib0e2q.others, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨⟨1, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨2, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨3, by norm_num⟩, by decide +kernel, rfl⟩
theorem p2 (sep : Sep) : StepA T 0 ((94372 : ℕ) / 2 ^ 20) :=
  Shlib0e2q.shellD sep (by decide +kernel) rfl (h2) (StepA.mono (p1 sep) (by norm_num))
theorem h3 : Shlib0e2n.Has T := by
  intro p hp
  simp only [Shlib0e2n.others, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨⟨1, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨2, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨3, by norm_num⟩, by decide +kernel, rfl⟩
theorem p3 (sep : Sep) : StepA T 0 ((110756 : ℕ) / 2 ^ 20) :=
  Shlib0e2n.shellD sep (by decide +kernel) rfl (h3) (StepA.mono (p2 sep) (by norm_num))
theorem h4 : Shlib0e2m.Has T := by
  intro p hp
  simp only [Shlib0e2m.others, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨⟨1, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨2, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨3, by norm_num⟩, by decide +kernel, rfl⟩
theorem p4 (sep : Sep) : StepA T 0 ((128451 : ℕ) / 2 ^ 20) :=
  Shlib0e2m.shellD sep (by decide +kernel) rfl (h4) (StepA.mono (p3 sep) (by norm_num))
/-- **The ball of radius .35.** -/
theorem ball (sep : Sep) : StepA T 0 (T.R 0) := StepA.mono (p4 sep) (by rw [R_eq]; norm_num)
end T25.B35T0
#print axioms T25.B35T0.ball
