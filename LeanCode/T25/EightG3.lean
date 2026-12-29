import T25.EightG3S
import T25.EightG3W1
import T25.EightG3W2
import T25.EightG3F1
import T25.EightG3F2
import T25.EightG3F3
import T25.EightG3F4

/-! # The certificate frozen_ge3.npz: n4 0..25, n7 0..25, n8 3..25 -/
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T25.C8.G3
open T25.Cls T25.Face T25.Face.K

theorem ok : OK C where
  len := by decide
  side := ⟨by decide, sS, sL⟩
  out := outer_of ou
  lam := by decide +kernel
  vb := (vecs_sound ve).1
  vx := fun c hc o ho => (vecs_sound ve).2.1 c (by revert hc; revert c; decide) o (by revert ho; revert o; decide)
  edge := fun c hc o ho => (vecs_sound ve).2.2 c (by revert hc; revert c; decide) o (by revert ho; revert o; decide)
  symm := sy
  n := by decide
  Q := by decide +kernel
  full := full_of (by decide +kernel) co
  goodS := (goodS_add PS0 (goodS_add PS1 (goodS_add PS2 PS3)))
  goodL := (goodL_add PL0 (goodL_add PL1 (goodL_add PL2 PL3)))
  K := by decide +kernel
theorem st_ok : StarsOK C 4 4 P8 5977262 P8 5977262 0 where
  words := by
    intro h h4 h7; interval_cases h
    · exact s4
    · exact s5
    · exact s6
    · exact words_split s70 s71 s72 s73
  labs := by
    intro h h4 h7; interval_cases h
    · exact l4
    · exact l5
    · exact l6
    · exact l7
  pot8 := p8
  pot9 := p8
  q8 := by decide +kernel
  q9 := by decide +kernel
  v8 := by decide +kernel
  v9 := by decide +kernel
  k9 := by decide +kernel
  big := fun h hh => by
    show g h = g 9 + _ * (h - 9)
    have a : g h = 43999695 + 0 * (h - 9) := by simp only [g, show h ≠ 4 by omega, show h ≠ 5 by omega, show h ≠ 6 by omega, show h ≠ 7 by omega, show h ≠ 8 by omega, if_false]
    rw [a, show g 9 = 43999695 from rfl]
theorem top (h07 : Known) : Shut8 fun x y z => (0 ≤ x ∧ x ≤ 25) ∧ (0 ≤ y ∧ y ≤ 25) ∧ (3 ≤ z ∧ z ≤ 25) := by
  refine shut (G := 584395723) ok st_ok (by decide +kernel) ?_ h07
  intro a b c d e h1 h2 h3
  show 584395723 ≤ a * 14439703 + b * 20311024 + c * 26182498 + d * 32054517 + e * 38022433
  obtain ⟨⟨h4, h5⟩, ⟨h6, h7⟩, h8, h9⟩ := h3
  have hd : d ≤ 8 := by omega
  have he : e ≤ 9 := by omega
  first
  | omega
  | (interval_cases e <;> interval_cases d <;> omega)
end T25.C8.G3
#print axioms T25.C8.G3.top
