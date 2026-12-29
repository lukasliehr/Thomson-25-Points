import T25.RefSym

/-! The symmetry group of the critical configuration: the images of the points 2, 8, 18 determine a map, and the
inner products leave two possible images. -/

namespace T25.Ref
open Finset CAP CAP.Interval
open scoped RealInnerProductSpace
noncomputable section
variable {p : PN}

/-- The inner products of the pairs `i, j` and `k, l` differ. -/
def farP (i j k l : ℕ) : Bool :=
  (fun u : Ball => gtQ pr bi u 1 10000 || gtQ pr bi (negB bi u) 1 10000) (ops.sub (bdot ops envNear 0 0 i j).v (bdot ops envNear 0 0 k l).v)

theorem farP_sound (h : Critical p) {i j k l : Fin 25} (e : farP i j k l = true) :
    ⟪conf p i, conf p j⟫ ≠ ⟪conf p k, conf p l⟫ := by
  intro z
  have H := fsub_sound (fenc_inner h i j) (fenc_inner h k l)
  rw [z, sub_self] at H
  rw [farP, Bool.or_eq_true] at e
  rcases e with e | e
  · have := gtQ_sound (by norm_num) e H
    norm_num at this
  · have := gtQ_sound (by norm_num) e (negB_sound H)
    norm_num at this

set_option maxRecDepth 100000 in
theorem frame_complete : ∀ i j : Fin 25, i ≠ j → farP i j 2 8 = false →
    ∀ k : Fin 25, i ≠ k → j ≠ k → farP i k 2 18 = false → farP j k 8 18 = false →
    ∃ q : Key, perm q 2 = i ∧ perm q 8 = j ∧ perm q 18 = k := by decide +kernel

private theorem codes : crd 2 0 = 2 ∧ crd 2 1 = 0 ∧ crd 2 2 = 0 ∧ crd 8 1 = 2 ∧ crd 8 2 = 0 ∧ crd 18 2 = 2 := by decide

/-- The images of the points 2, 8, 18 determine a linear map. -/
theorem landmark_ext (p : PN) (R S : V ≃ₗᵢ[ℝ] V) (h0 : R (conf p 2) = S (conf p 2))
    (h1 : R (conf p 8) = S (conf p 8)) (h2 : R (conf p 18) = S (conf p 18)) : R = S := by
  have r0 : rR p 2 ≠ 0 := (rR_pos p 2).ne'
  have r1 : rR p 8 ≠ 0 := (rR_pos p 8).ne'
  have r2 : rR p 18 ≠ 0 := (rR_pos p 18).ne'
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := codes
  have z0 : cval p 0 = 0 := (one_mul _).trans Nat.cast_zero
  have z2 : cval p 2 = 1 := (one_mul _).trans Nat.cast_one
  have a0 : conf p 2 0 = rR p 2 := (conf_val p 2 0).trans (by rw [zR_cval]; change cval p (crd 2 0) * _ = _; rw [c1, z2, one_mul]; rfl)
  have a1 : conf p 2 1 = 0 := (conf_val p 2 1).trans (by rw [zR_cval]; change cval p (crd 2 1) * _ = _; rw [c2, z0, zero_mul])
  have a2 : conf p 2 2 = 0 := (conf_val p 2 2).trans (by rw [zR_cval]; change cval p (crd 2 2) * _ = _; rw [c3, z0, zero_mul])
  have b1 : conf p 8 1 = rR p 8 := (conf_val p 8 1).trans (by rw [zR_cval]; change cval p (crd 8 1) * _ = _; rw [c4, z2, one_mul]; rfl)
  have b2 : conf p 8 2 = 0 := (conf_val p 8 2).trans (by rw [zR_cval]; change cval p (crd 8 2) * _ = _; rw [c5, z0, zero_mul])
  have d2 : conf p 18 2 = rR p 18 := (conf_val p 18 2).trans (by rw [zR_cval]; change cval p (crd 18 2) * _ = _; rw [c6, z2, one_mul]; rfl)
  apply DFunLike.ext
  intro v
  have dec : v = (v 2 / rR p 18) • conf p 18 + ((v 1 - v 2 / rR p 18 * conf p 18 1) / rR p 8) • conf p 8 +
      ((v 0 - v 2 / rR p 18 * conf p 18 0 - (v 1 - v 2 / rR p 18 * conf p 18 1) / rR p 8 * conf p 8 0) / rR p 2) • conf p 2 := by
    apply ext3
    · show v 0 = _ * conf p 18 0 + _ * conf p 8 0 + _ * conf p 2 0
      rw [a0, div_mul_cancel₀ _ r0]; ring
    · show v 1 = _ * conf p 18 1 + _ * conf p 8 1 + _ * conf p 2 1
      rw [a1, b1, div_mul_cancel₀ _ r1]; ring
    · show v 2 = _ * conf p 18 2 + _ * conf p 8 2 + _ * conf p 2 2
      rw [d2, a2, b2, div_mul_cancel₀ _ r2]; ring
  rw [dec]
  simp only [map_add, map_smul, h0, h1, h2]

/-- Every symmetry of the critical configuration is one of the two maps. -/
theorem sym_classified (h : Critical p) (R : V ≃ₗᵢ[ℝ] V)
    (hR : Set.range (R ∘ conf p) = Set.range (conf p)) : ∃ k, R = symMap k := by
  have hh (i : Fin 25) : ∃ l, R (conf p i) = conf p l := by
    have hm : R (conf p i) ∈ Set.range (conf p) := by rw [← hR]; exact ⟨i, rfl⟩
    obtain ⟨l, hl⟩ := hm
    exact ⟨l, hl.symm⟩
  choose σ hσ using hh
  have hs : Function.Injective σ := fun i j e =>
    h.admissible.1 (R.injective ((hσ i).trans ((congrArg (conf p) e).trans (hσ j).symm)))
  have g (i j : Fin 25) : farP (σ i) (σ j) i j = false := by
    rw [← Bool.not_eq_true]
    refine fun e => farP_sound h e ?_
    rw [← hσ, ← hσ, R.inner_map_map]
  obtain ⟨q, q0, q1, q2⟩ := frame_complete (σ 2) (σ 8) (hs.ne (by decide)) (g 2 8) (σ 18) (hs.ne (by decide)) (hs.ne (by decide))
    (g 2 18) (g 8 18)
  exact ⟨q, landmark_ext p _ _ ((hσ 2).trans (by rw [← q0]; exact (act p q 2).symm))
    ((hσ 8).trans (by rw [← q1]; exact (act p q 8).symm)) ((hσ 18).trans (by rw [← q2]; exact (act p q 18).symm))⟩

theorem sym_preserves (p : PN) (k : Key) : Set.range (symMap k ∘ conf p) = Set.range (conf p) := by
  have e : symMap k ∘ conf p = conf p ∘ perm k := funext (act p k)
  rw [e]
  exact (Finite.injective_iff_surjective.mp (perm_inj k)).range_comp _

theorem _root_.T25.Critical.symmetries (h : Critical p) (R : V ≃ₗᵢ[ℝ] V) :
    Set.range (R ∘ conf p) = Set.range (conf p) ↔ Symm2 R := by
  constructor
  · intro hR
    obtain ⟨a, rfl⟩ := sym_classified h R hR
    have s0 : sgb a 0 = false := by cases a <;> rfl
    have s1 : sgb a 1 = false := by cases a <;> rfl
    have s2 : sgb a 2 = a := by cases a <;> rfl
    refine ⟨sg a, by cases a <;> simp [sg], fun v => ⟨?_, ?_, ?_⟩⟩
    · show sg (sgb a 0) * v 0 = v 0; rw [s0]; exact one_mul _
    · show sg (sgb a 1) * v 1 = v 1; rw [s1]; exact one_mul _
    · show sg (sgb a 2) * v 2 = sg a * v 2; rw [s2]
  · have key (a : Bool) (hR : ∀ v : V, R v 0 = v 0 ∧ R v 1 = v 1 ∧ R v 2 = sg a * v 2) : R = symMap a := by
      have s0 : sgb a 0 = false := by cases a <;> rfl
      have s1 : sgb a 1 = false := by cases a <;> rfl
      have s2 : sgb a 2 = a := by cases a <;> rfl
      refine DFunLike.ext _ _ fun v => ext3 ?_ ?_ ?_
      · rw [(hR v).1]; show v 0 = sg (sgb a 0) * v 0; rw [s0]; exact (one_mul _).symm
      · rw [(hR v).2.1]; show v 1 = sg (sgb a 1) * v 1; rw [s1]; exact (one_mul _).symm
      · rw [(hR v).2.2]; show sg a * v 2 = sg (sgb a 2) * v 2; rw [s2]
    rintro ⟨s, rfl | rfl, hR⟩
    · rw [key false hR]; exact sym_preserves p _
    · rw [key true hR]; exact sym_preserves p _

end
end T25.Ref
