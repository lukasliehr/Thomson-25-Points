import T25.RefRoot
import T25.Interface

/-! Chords of the reference configuration at the critical point. -/

namespace T25.Ref
open Finset CAP CAP.Interval CaseGeometry
open scoped RealInnerProductSpace
noncomputable section
variable {p : PN}

/-- The enclosures of the inner products. -/
theorem fenc_inner (h : Critical p) (i j : Fin 25) :
    FEnc pr bi (bdot ops envNear 0 0 i j).v ⟪conf p i, conf p j⟫ := by
  rw [inner_conf]
  exact (has_dot (k := 0) (l := 0) (near_env h) i j).v

private def test (i j : ℕ) (u : Ball) : Bool :=
  ltQ pr bi u 1541671 2000000 && cond (isEdge i j) (gtQ pr bi u 1170079 2000000) (ltQ pr bi u 24829711 50000000)

private theorem pair_check_eq : pairCheck = pairsAll 25 (fun i j => test i j (bdot ops envNear 0 0 i j).v) := rfl

private theorem test_ok {i j : ℕ} (hij : i < j) (hj : j < 25) : test i j (bdot ops envNear 0 0 i j).v = true :=
  pairsAll_sound (pair_check_eq.symm.trans pair_ok) hij hj

private theorem test_sound {i j : ℕ} {u : Ball} {x : ℝ} (hu : FEnc pr bi u x) (c : test i j u = true) :
    x < 1541671 / 2000000 ∧ (isEdge i j = true → 1170079 / 2000000 < x) ∧ (isEdge i j = false → x < 24829711 / 50000000) := by
  rw [test, Bool.and_eq_true] at c
  refine ⟨?_, fun e => ?_, fun e => ?_⟩
  · exact_mod_cast ltQ_sound (by norm_num) c.1 hu
  · have c2 := c.2
    rw [e] at c2
    exact_mod_cast gtQ_sound (by norm_num) c2 hu
  · have c2 := c.2
    rw [e] at c2
    exact_mod_cast ltQ_sound (by norm_num) c2 hu

theorem pairs (h : Critical p) {i j : Fin 25} (hij : i < j) :
    ⟪conf p i, conf p j⟫ < 1541671 / 2000000 ∧
    (isEdge i j = true → 1170079 / 2000000 < ⟪conf p i, conf p j⟫) ∧
    (isEdge i j = false → ⟪conf p i, conf p j⟫ < 24829711 / 50000000) :=
  test_sound (fenc_inner h i j) (test_ok hij j.isLt)

theorem _root_.T25.Critical.unit (_ : Critical p) (i : Fin 25) : ‖conf p i‖ = 1 := conf_unit p i

theorem chord_sq (p : PN) (i j : Fin 25) : chord (conf p) i j ^ 2 = 2 - 2 * ⟪conf p i, conf p j⟫ := by
  rw [chord, norm_sub_sq_real, conf_unit, conf_unit]; ring

theorem chord_comm (Y : Config) (i j : Fin 25) : chord Y i j = chord Y j i := norm_sub_rev _ _

/-- All chords exceed 0.677. -/
theorem _root_.T25.Critical.chord_gt (h : Critical p) {i j : Fin 25} (hij : i ≠ j) : 0.677 < chord (conf p) i j := by
  wlog hl : i < j generalizing i j
  · rw [chord_comm]; exact this hij.symm (lt_of_le_of_ne (not_lt.mp hl) hij.symm)
  have b := (pairs h hl).1
  have s := chord_sq p i j
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  change _ < chord (conf p) i j ^ 2
  rw [s]; norm_num; linarith

/-- The chords of the 68 edges are below 0.911. -/
theorem _root_.T25.Critical.edge_lt (h : Critical p) {i j : Fin 25} (hij : i ≠ j)
    (e : adjacent refRow i j = true) : chord (conf p) i j < 0.911 := by
  wlog hl : i < j generalizing i j
  · rw [chord_comm]
    exact this hij.symm (by rw [refRow_symm]; exact e) (lt_of_le_of_ne (not_lt.mp hl) hij.symm)
  have b := (pairs h hl).2.1 (by rw [isEdge_row]; exact e)
  have s := chord_sq p i j
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [s]; norm_num; linarith

/-- All other chords are above 1.0034. -/
theorem _root_.T25.Critical.nonedge_gt (h : Critical p) {i j : Fin 25} (hij : i ≠ j)
    (e : adjacent refRow i j = false) : 1.0034 < chord (conf p) i j := by
  wlog hl : i < j generalizing i j
  · rw [chord_comm]
    exact this hij.symm (by rw [refRow_symm]; exact e) (lt_of_le_of_ne (not_lt.mp hl) hij.symm)
  have b := (pairs h hl).2.2 (by rw [isEdge_row]; exact e)
  have s := chord_sq p i j
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  change _ < chord (conf p) i j ^ 2
  rw [s]; norm_num; linarith

theorem _root_.T25.Critical.admissible (h : Critical p) : admissible (conf p) := by
  refine ⟨fun i j e => by_contra fun hij => ?_, h.unit⟩
  have c := h.chord_gt hij
  rw [chord, e, sub_self, norm_zero] at c
  norm_num at c

theorem _root_.T25.Critical.energy_lt (h : Critical p) : F p < 243.81276029876574 := by
  refine (digits h).2.2.trans ?_
  norm_num [e0]

theorem _root_.T25.Critical.energy_lt_U (h : Critical p) : F p < U := by
  refine h.energy_lt.trans ?_
  norm_num [U]

/-- There is an admissible configuration with energy below the threshold `U`. -/
theorem exists_below : ∃ X : Config, admissible X ∧ energy X < U := by
  obtain ⟨p, h⟩ := exists_critical
  exact ⟨conf p, h.admissible, h.energy_lt_U⟩

/-- A minimizer has energy below `U`: the first part of `S07`. -/
theorem _root_.T25.minimizes.energy_lt_U {Y : Config} (hY : minimizes Y) : energy Y < U := by
  obtain ⟨X, h1, h2⟩ := exists_below
  exact (hY.2 X h1).trans_lt h2

end
end T25.Ref
