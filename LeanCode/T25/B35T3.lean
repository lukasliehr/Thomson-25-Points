import T25.List35
import T25.ShellTwo
import T25.ShellLeaf
import T25.Bllib10740x18B
import T25.Shlib10740e2k3
import T25.Shlib10740e2j2
import T25.Shlib10740e2i4
import T25.Shlib10740e2g
import T25.Shlib10740w2

/-! The ball of the table 3 of the list `T25.List35`. -/

namespace T25.B35T3
open T25 T25.Start T25.Ref T25.Ref.Cert T25.List35
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem h0 : Bllib10740x18.Has T := by
  intro p hp
  simp only [Bllib10740x18.others, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨⟨1, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨2, by norm_num⟩, by decide +kernel, rfl⟩
theorem p0 (sep : Sep) : StepA T 3 ((33973 : ℕ) / 2 ^ 20) :=
  BallAt.toA (Bllib10740x18.ball sep (by decide +kernel) rfl (h0)) (by decide +kernel)
theorem h1 : Shlib10740e2k3.Has T := by
  intro p hp
  simp only [Shlib10740e2k3.others, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨⟨0, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨1, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨2, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨3, by norm_num⟩, by decide +kernel, rfl⟩
theorem p1 (sep : Sep) : StepA T 3 ((41109 : ℕ) / 2 ^ 20) :=
  Shlib10740e2k3.shellD sep (by decide +kernel) rfl (h1) (StepA.mono (p0 sep) (by norm_num))
theorem h2 : Shlib10740e2j2.Has T := by
  intro p hp
  simp only [Shlib10740e2j2.others, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨⟨0, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨1, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨2, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨3, by norm_num⟩, by decide +kernel, rfl⟩
theorem p2 (sep : Sep) : StepA T 3 ((50752 : ℕ) / 2 ^ 20) :=
  Shlib10740e2j2.shellD sep (by decide +kernel) rfl (h2) (StepA.mono (p1 sep) (by norm_num))
theorem h3 : Shlib10740e2i4.Has T := by
  intro p hp
  simp only [Shlib10740e2i4.others, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨⟨0, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨1, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨2, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨3, by norm_num⟩, by decide +kernel, rfl⟩
theorem p3 (sep : Sep) : StepA T 3 ((65536 : ℕ) / 2 ^ 20) :=
  Shlib10740e2i4.shellD sep (by decide +kernel) rfl (h3) (StepA.mono (p2 sep) (by norm_num))
theorem h4 : Shlib10740e2g.Has T := by
  intro p hp
  simp only [Shlib10740e2g.others, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨⟨0, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨1, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨2, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨3, by norm_num⟩, by decide +kernel, rfl⟩
theorem p4 (sep : Sep) : StepA T 3 ((94372 : ℕ) / 2 ^ 20) :=
  Shlib10740e2g.shellD sep (by decide +kernel) rfl (h4) (StepA.mono (p3 sep) (by norm_num))
theorem h5 : Shlib10740w2.Has T := by
  intro p hp
  simp only [Shlib10740w2.others, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨⟨0, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨1, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨2, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨3, by norm_num⟩, by decide +kernel, rfl⟩
theorem p5 (sep : Sep) : StepA T 3 ((128451 : ℕ) / 2 ^ 20) :=
  Shlib10740w2.shellD sep (by decide +kernel) rfl (h5) (StepA.mono (p4 sep) (by norm_num))
/-- **The ball of radius .35.** -/
theorem ball (sep : Sep) : StepA T 3 (T.R 3) := StepA.mono (p5 sep) (by rw [R_eq]; norm_num)
end T25.B35T3
#print axioms T25.B35T3.ball
