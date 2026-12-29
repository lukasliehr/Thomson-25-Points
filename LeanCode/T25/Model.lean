import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Definitions of the statement of `Showcase.lean`: configurations of 25 unit vectors, the energy
and the reference family. -/

open scoped BigOperators

namespace T25

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev Label := Fin 25
abbrev Config := Fin 25 → V

noncomputable def energy (X : Fin 25 → V) : ℝ :=
  ∑ i : Fin 25, ∑ j : Fin 25, if i < j then (‖X i - X j‖)⁻¹ else (0 : ℝ)

def admissible (X : Fin 25 → V) : Prop := Function.Injective X ∧ ∀ i, ‖X i‖ = 1

/-- Directions of the points of the reference family with 24 parameters. The family is preserved by the change of the sign of
the third coordinate: `2, 8, 13, 15, 23` are in the plane `z = 0`, and the pairs `0, 22`, `1, 18`, `3, 16`, `4, 9`, `5, 12`,
`6, 7`, `10, 24`, `11, 21`, `14, 19`, `17, 20` are exchanged. The point `2` is `(1, 0, 0)`. -/
def coords (p : Fin 24 → ℝ) : Fin 25 → Fin 3 → ℝ := ![
  ![p 0, p 1, -1], ![p 2, p 3, -1], ![1, 0, 0],
  ![p 4, p 5, 1], ![p 6, p 7, 1], ![p 8, p 9, 1],
  ![p 10, p 11, -1], ![p 10, p 11, 1], ![p 12, 1, 0],
  ![p 6, p 7, -1], ![p 13, p 14, -1], ![p 15, p 16, 1],
  ![p 8, p 9, -1], ![-1, p 17, 0], ![p 18, p 19, 1],
  ![p 20, -1, 0], ![p 4, p 5, -1], ![p 21, p 22, -1],
  ![p 2, p 3, 1], ![p 18, p 19, -1], ![p 21, p 22, 1],
  ![p 15, p 16, -1], ![p 0, p 1, 1], ![1, p 23, 0],
  ![p 13, p 14, 1]]

/-- The reference family: the directions `coords p i`, scaled to the sphere. -/
noncomputable def conf (p : Fin 24 → ℝ) (i : Fin 25) : V :=
  WithLp.toLp 2 fun m => coords p i m / Real.sqrt (coords p i 0 ^ 2 + coords p i 1 ^ 2 + coords p i 2 ^ 2)

/-- The energy of the reference family. -/
noncomputable def F (p : Fin 24 → ℝ) : ℝ := energy (conf p)

def Congruent (Y X : Config) : Prop :=
  ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 25)), ∀ i, Y i = R (X (σ i))

end T25
