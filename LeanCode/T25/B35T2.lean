import T25.List35
import T25.ShellTwo
import T25.ShellLeaf
import T25.Bllib7162B
import T25.Bllib7162z2xB
import T25.Bllib7162z1xB
import T25.Shlib7162w2

/-! The ball of the table 2 of the list `T25.List35`. -/

namespace T25.B35T2
open T25 T25.Start T25.Ref T25.Ref.Cert T25.List35
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem h0 : Bllib7162.Has T := by
  intro p hp
  simp only [Bllib7162.others, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨⟨1, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨3, by norm_num⟩, by decide +kernel, rfl⟩
theorem p0 (sep : Sep) : StepA T 2 ((37853 : ℕ) / 2 ^ 20) :=
  BallAt.toA (Bllib7162.ball sep (by decide +kernel) rfl (h0)) (by decide +kernel)
theorem h1 : Bllib7162z2x.Has T := by
  intro p hp
  simp only [Bllib7162z2x.others, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨⟨0, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨1, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨3, by norm_num⟩, by decide +kernel, rfl⟩
theorem hc1 : Shlib7162z2.Has T := by
  intro p hp
  simp only [Shlib7162z2.others, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨⟨0, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨1, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨2, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨3, by norm_num⟩, by decide +kernel, rfl⟩
theorem p1 (sep : Sep) : StepA T 2 ((65536 : ℕ) / 2 ^ 20) :=
  Bllib7162z2x.shell sep (by decide +kernel) rfl (h1) hc1 (StepA.mono (p0 sep) (by norm_num))
theorem h2 : Bllib7162z1x.Has T := by
  intro p hp
  simp only [Bllib7162z1x.others, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨⟨0, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨1, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨3, by norm_num⟩, by decide +kernel, rfl⟩
theorem hc2 : Shlib7162z1.Has T := by
  intro p hp
  simp only [Shlib7162z1.others, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨⟨0, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨1, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨2, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨3, by norm_num⟩, by decide +kernel, rfl⟩
theorem p2 (sep : Sep) : StepA T 2 ((94371 : ℕ) / 2 ^ 20) :=
  Bllib7162z1x.shell sep (by decide +kernel) rfl (h2) hc2 (StepA.mono (p1 sep) (by norm_num))
theorem h3 : Shlib7162w2.Has T := by
  intro p hp
  simp only [Shlib7162w2.others, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨⟨0, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨1, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨2, by norm_num⟩, by decide +kernel, rfl⟩
  · exact ⟨⟨3, by norm_num⟩, by decide +kernel, rfl⟩
theorem p3 (sep : Sep) : StepA T 2 ((128451 : ℕ) / 2 ^ 20) :=
  Shlib7162w2.shellD sep (by decide +kernel) rfl (h3) (StepA.mono (p2 sep) (by norm_num))
/-- **The ball of radius .35.** -/
theorem ball (sep : Sep) : StepA T 2 (T.R 2) := StepA.mono (p3 sep) (by rw [R_eq]; norm_num)
end T25.B35T2
#print axioms T25.B35T2.ball
