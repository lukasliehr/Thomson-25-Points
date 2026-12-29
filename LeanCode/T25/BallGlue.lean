import T25.Main
import T25.RefDuel

/-! # The domain of the ball part and the induction over the balls

`Phys X R` is the ball around the table `X`: after a relabelling and an isometry the squared distance is at most `R`. The domain `Balls X R` of the
ball part is the union of finitely many such balls. This is the interface between the near part and the ball part: the near part shows
`SNear (Balls X R) r` for the remaining hulls `r`; the ball part shows for every ball that a minimizer in it is a copy of the reference
or lies in an earlier ball (`Step`). -/

namespace T25.Glue
open Finset
open scoped RealInnerProductSpace

/-- After a relabelling and an isometry the squared distance to the table is at most `R`. -/
def Phys (X : Config) (R : ℝ) (Y : Config) : Prop := ∃ (σ : Equiv.Perm Label) (Q : V ≃ₗᵢ[ℝ] V), Ref.mass (Q ∘ Y ∘ σ - X) ≤ R

/-- The union of the start balls. -/
def Balls {n : ℕ} (X : Fin n → Config) (R : Fin n → ℝ) (Y : Config) : Prop := ∃ t, Phys (X t) (R t) Y

/-- What the ball part shows for the ball `t`: a minimizer in it is a copy of the reference, or it lies in an earlier ball. The minimizer is given
relabelled and rotated. -/
def Step {n : ℕ} (X : Fin n → Config) (R : Fin n → ℝ) (t : Fin n) : Prop :=
  ∀ p, Critical p → ∀ Y, minimizes Y → Ref.mass (Y - X t) ≤ R t → Congruent Y (conf p) ∨ ∃ s, s < t ∧ Phys (X s) (R s) Y

theorem Phys.mono {X Y : Config} {R R' : ℝ} (h : Phys X R Y) (l : R ≤ R') : Phys X R' Y :=
  let ⟨σ, Q, m⟩ := h; ⟨σ, Q, m.trans l⟩

theorem minimizes_iso {Y : Config} (h : minimizes Y) (Q : V ≃ₗᵢ[ℝ] V) : minimizes (Q ∘ Y) :=
  ⟨⟨Q.injective.comp h.1.1, fun i => by rw [Function.comp_apply, Q.norm_map, h.1.2]⟩, fun Z hZ => by rw [Ref.energy_map]; exact h.2 Z hZ⟩

theorem congruent_iso {X Y : Config} (Q : V ≃ₗᵢ[ℝ] V) (h : Congruent (Q ∘ Y) X) : Congruent Y X :=
  let ⟨R, σ, e⟩ := h; ⟨R.trans Q.symm, σ, fun i => by have := e i; simp only [Function.comp_apply] at this; simp [← this]⟩

/-- **The balls lead to the reference.** -/
theorem ends {n : ℕ} {X : Fin n → Config} {R : Fin n → ℝ} (ball : ∀ t, Step X R t) : SEnd (Balls X R) := by
  intro p cr Y hY ⟨t, ht⟩
  induction t using WellFoundedLT.induction with
  | _ t ih =>
    obtain ⟨σ, Q, m⟩ := ht
    rcases ball t p cr (Q ∘ Y ∘ σ) (minimizes_iso (minimizes_perm hY σ) Q) m with h | ⟨s, hst, τ, Q', m'⟩
    · exact congruent_perm σ (congruent_iso Q h)
    · exact ih s hst ⟨τ.trans σ, Q.trans Q', by simpa [Function.comp_def] using m'⟩

/-- The way into a ball from the Gram distance: `Frame m X` is a bound of the second moments of the table. The first condition excludes the far
branch of the quadratic inequality, the second gives the radius. -/
theorem phys_of_gram {m G R : ℝ} {X Y : Config} (hX : ∀ i, ‖X i‖ = 1) (fr : Ref.Frame m X) (hY : ∀ i, ‖Y i‖ = 1) {σ : Equiv.Perm Label}
    (h : Ref.gram X (Y ∘ σ) ≤ G) (h1 : 12 * G < m ^ 2) (h0 : 0 ≤ R) (h2 : G ≤ m * R - R ^ 2 / 2) (h3 : R ≤ m) : Phys X R Y := by
  obtain ⟨Q, _, a, b⟩ := Ref.align (Y := Y ∘ σ) hX fr fun i => hY (σ i)
  refine ⟨σ, Q, ?_⟩
  have m0 : 0 ≤ Ref.mass (Q ∘ (Y ∘ σ) - X) := sum_nonneg fun _ _ => sq_nonneg _
  generalize Ref.mass (Q ∘ (Y ∘ σ) - X) = M at *
  have g0 : M < m := by
    have : M ^ 2 < m ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 (h0.trans h3) this
  by_contra hc
  nlinarith

end T25.Glue
