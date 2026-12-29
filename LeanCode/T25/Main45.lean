import T25.List45
import T25.Main35
import T25.B35T2
import T25.ListMono
import T25.StepRad

/-! # The main theorem from the open statements, common radius .45

As `Main35`, but the search trees may use the four tables with the radius .45. The balls of radius .35 (list of radius .35) stay as they are; for every table one more statement leads from .35 to .45.
Trees and leaves that were proved for the list of radius .35 stay valid (`tree_of_35`). -/
namespace T25
open T25.Start T25.Tab T25.Gen

namespace List45
/-- the squares of the radii .35 and .45 -/
theorem R35 (t : Fin 4) : List35.T.R t = ((1225 : ℕ) : ℝ) / 10000 := List35.R_eq t
theorem tabs : T.D = List35.T.D := by
  funext t; change dX (x t) = dX (List35.x t)
  obtain ⟨t, ht⟩ := t
  interval_cases t <;> rfl
/-- **A piece of a ball or a shell that was proved for the list of radius .35 holds for the list of radius .45.** -/
theorem of35 {t : Fin 4} {ρ : ℝ} (h : StepA List35.T t ρ) : StepA T t ρ := h.common tabs (fun _ => rfl) fun _ => rfl
theorem wider : Wider List35.TT TT := by
  refine ⟨le_rfl, fun k hk => ?_⟩
  have hk : k < 4 := hk
  interval_cases k <;> exact ⟨rfl, by decide⟩
/-- A search tree for the list of radius .35. -/
theorem tree_of_35 {r : ℕ} (h : Valley List35.TT r) : Valley TT r := h.wider wider
end List45

/-- Two points of a minimizer are farther apart than .57 (proved). -/
theorem sep : Start.Sep := fun Y hY i j h => by
  have := (known.s07 Y hY).2 i j h; norm_num at this ⊢; exact this

/-- **The open statements** with the common radius .45. -/
structure Rest45 : Prop where
  /-- searches: every hull of a minimizer with degrees 4 to 7 in one of the 52 classes `(n4, n7)` of `S7` is one of h0 .. h247 -/
  seven : ∀ p ∈ S7, Done FL25 fun x y => x = p.1 ∧ y = p.2
  /-- searches: the 31 classes with one vertex of degree 8 are impossible -/
  eight : ∀ p ∈ S8, C8.Shut8 fun x y z => z = 1 ∧ (x, y) = p
  /-- search trees: a minimizer with one of these hulls is near one of the four tables (or the hull is impossible) -/
  tree : ∀ r ∈ FL25, Valley List45.TT r
  /-- the balls of radius .35 of 6066, 429 and the optimum (9050 is proved: `B35T2.ball`) -/
  b6066 : StepA List35.T 0 (List35.T.R 0)
  b429 : StepA List35.T 1 (List35.T.R 1)
  bX : StepA List35.T 3 (List35.T.R 3)
  /-- the shells from .35 to .45 -/
  s6066 : StepA List35.T 0 (List35.T.R 0) → StepA List35.T 0 (List45.T.R 0)
  s429 : StepA List35.T 1 (List35.T.R 1) → StepA List35.T 1 (List45.T.R 1)
  s9050 : StepA List35.T 2 (List35.T.R 2) → StepA List35.T 2 (List45.T.R 2)
  sX : StepA List35.T 3 (List35.T.R 3) → StepA List35.T 3 (List45.T.R 3)

/-- **The main theorem from the open statements.** -/
theorem thomson25_of_left45 (H : Rest45) : Thm25 :=
  thomson25_of_tabsN List45.T known (fun kn => hulls_of_searches kn H.seven H.eight) (fun _ r hr => List45.near (H.tree r hr)) fun _ t => by
    obtain ⟨t, ht⟩ := t
    interval_cases t
    · exact (List45.of35 (H.s6066 H.b6066)).toN
    · exact (List45.of35 (H.s429 H.b429)).toN
    · exact (List45.of35 (H.s9050 (B35T2.ball sep))).toN
    · exact (List45.of35 (H.sX H.bX)).toN
end T25
#print axioms T25.thomson25_of_left45
