import T25.OneTab
import T25.CovSound
import T25.RefAlign

/-! # From a cover of a hull to the balls around a list of tables

`near_of_cover`: if every piece of a cover is impossible or leads to a table of the list, a minimizer with this hull is near one of the tables.
`gram_of_near`: the same distance for the exact products of a configuration `X` that the table rounds. -/
noncomputable section
namespace T25.Tab
open Finset T25.One T25.One.K T25.Cov T25.Cov.K CaseGeometry

/-- Every minimizer with the hull `r` is near one of the tables. -/
def Valley (TT : List K.Tb) (r : ℕ) : Prop := ∀ Y, minimizes Y → ∀ A : Faceted Y, IsRow A r → Near TT Y

theorem valley_of_cover {TT : List K.Tb} {r : ℕ} {R : RW} (ok : Ok r R) {P : List Pc} {M : List Au} {S : List Se} (hM : ∀ m ∈ M, auK R m = true)
    (hp : ∀ p ∈ P, pcK p = true) (hS : ∀ s ∈ S, seK false R P M s = true) (hs : ∃ c, S.map Se.c = [c] ∧ fullK c = true)
    (X : ∀ p ∈ P, Excl R p.st ∨ NearAt TT R p.st) : Valley TT r := by
  intro Y hY A hA
  obtain ⟨c, e, h⟩ := hs
  obtain ⟨p, hp, σ, f, c⟩ := cover_sound ok hM hp (W := false) nofun hS (e ▸ Starts.full ok h) hY A hA
  rcases X p hp with x | x
  · exact (x Y hY A σ f c).elim
  · exact x Y hY A σ f c

/-- An impossible box satisfies the statement for every list. -/
theorem NearAt.of_excl {TT : List K.Tb} {R : RW} {c : ℕ} (h : Excl R c) : NearAt TT R c := fun Y hY A σ f cc => (h Y hY A σ f cc).elim

/-- One start box: its own pieces and its own subdivision. -/
theorem nearAt_of_cover {TT : List K.Tb} {r : ℕ} {R : RW} (ok : Ok r R) {P : List Pc} {M : List Au} (hM : ∀ m ∈ M, auK R m = true) (hP : ∀ p ∈ P, pcK p = true)
    {s : Se} (hS : seK false R P M s = true) (X : ∀ p ∈ P, NearAt TT R p.st) : NearAt TT R s.c := by
  intro Y hY A σ f cc
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hS
  obtain ⟨p, hp, g, ga, gc⟩ := cv_sound (W := false) (Y := Y) (σ := σ) ok hM hP nofun s.T s.c h2 cc (box_inv h1)
  exact X p hp _ hY A (g.trans σ) (fun i j => by rw [Equiv.trans_apply, Equiv.trans_apply, f, ga]) gc

/-- The start boxes of a hull together. -/
theorem valley_of_starts {TT : List K.Tb} {r : ℕ} {R : RW} {L : List ℕ} (S : Starts r R L) (X : ∀ c ∈ L, NearAt TT R c) : Valley TT r := by
  intro Y hY A hA
  obtain ⟨c, hc, σ, f, cc⟩ := S Y hY A hA
  exact X c hc Y hY A σ f cc

/-- The rounded products of table `k` belong to the configuration `X`. -/
theorem gram_of_near {TT : List K.Tb} {k : ℕ} {X Y : Config} {ρ : Equiv.Perm Label} {e a G : ℝ} (a0 : 0 < a)
    (hX : pairs (fun i j => (tv TT k i j - product X i j) ^ 2) ≤ e) (hG : (1 + a) * bv TT k + (1 + 1 / a) * e ≤ G)
    (h : pairs (fun i j => (product Y (ρ i) (ρ j) - tv TT k i j) ^ 2) < bv TT k) : Ref.gram X (Y ∘ ρ) ≤ G := by
  have h1 : Ref.gram X (Y ∘ ρ) ≤ pairs fun i j => (1 + a) * (product Y (ρ i) (ρ j) - tv TT k i j) ^ 2 + (1 + 1 / a) * (tv TT k i j - product X i j) ^ 2 := by
    refine pairs_mono (f := fun i j => (product (Y ∘ ρ) i j - product X i j) ^ 2) fun i j _ => ?_
    show (product Y (ρ i) (ρ j) - product X i j) ^ 2 ≤ _
    generalize product Y (ρ i) (ρ j) = y; generalize product X i j = x; generalize tv TT k i j = t
    have k : (1 + a) * (y - t) ^ 2 + (1 + 1 / a) * (t - x) ^ 2 - (y - x) ^ 2 = (a * (y - t) - (t - x)) ^ 2 / a := by field_simp; ring
    have := div_nonneg (sq_nonneg (a * (y - t) - (t - x))) a0.le
    linarith
  rw [pairs_add, pairs_mul, pairs_mul] at h1
  have b1 := mul_le_mul_of_nonneg_left h.le (by linarith : 0 ≤ 1 + a)
  have b2 := mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ 1 + 1 / a)
  linarith
end T25.Tab
#print axioms T25.Tab.valley_of_cover
#print axioms T25.Tab.gram_of_near
#print axioms T25.Tab.nearAt_of_cover
#print axioms T25.Tab.valley_of_starts
