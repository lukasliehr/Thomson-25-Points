import T25.CnP
import T25.RefKind

/-! **The comparison with a table under the inequalities of copies**: the conclusion of `TabOk.compare` with the additional term `l(d) |d|²`, and with a constant for
every pair polynomial. -/

namespace T25.Ref
open Finset
open scoped RealInnerProductSpace

/-- The scalar inequality of a pair with a constant. -/
def SlotC (γ R2 : ℝ) (b : Fin 11 → ℝ) (c s lo hi : ℝ) : Prop :=
  ∀ r q L : ℝ, lo ≤ r → r ≤ hi → (r - s) ^ 2 ≤ q → 0 ≤ L → L + q / 2 ≤ R2 →
    pol b ((r ^ 2 - s ^ 2 - q) / 2) q L ≤ truth γ s r ((r ^ 2 - s ^ 2 - q) / 2) q L + c

theorem SlotOK.toC {γ R2 : ℝ} {b : Fin 11 → ℝ} {s lo hi : ℝ} (h : SlotOK γ R2 b s lo hi) : SlotC γ R2 b 0 s lo hi := fun r q L h1 h2 h3 h4 h5 => by
  rw [add_zero]; exact h r q L h1 h2 h3 h4 h5

/-- The sum of the pair polynomials is a lower bound. -/
theorem table_low {X Y : Config} (hX : ∀ i, ‖X i‖ = 1) (hY : ∀ i, ‖Y i‖ = 1) (sy : stationary Y) {γ R2 : ℝ} (hR : mass (Y - X) ≤ R2)
    (w : Fin 25 → Fin 25 → Fin 11 → ℝ) {c lo hi : Fin 25 → Fin 25 → ℝ}
    (slots : ∀ i j, i < j → lo i j ≤ chord Y i j ∧ chord Y i j ≤ hi i j ∧ SlotC γ R2 (w i j) (c i j) (chord X i j) (lo i j) (hi i j)) :
    polSum X w (Y - X) ≤ (1 + 2 * γ) * (energy Y - energy X) - (1 + γ) * ∑ i, ⟪force X i, (Y - X) i⟫ + pairSum c := by
  have id := force_table hX hY sy γ
  set d := Y - X with hd
  have low : polSum X w d ≤ (1 + 2 * γ) * (energy Y - energy X) - (1 + γ) * ∑ i, ⟪force X i, d i⟫ + pairSum c := by
    rw [id, add_sub_cancel_right, ← pairSum_add]
    refine pairSum_le fun i j hij => ?_
    obtain ⟨h1, h2, sl⟩ := slots i j hij
    have vy : Y i - Y j = (X i - X j) + (d i - d j) := by rw [hd]; simp only [Pi.sub_apply]; abel
    have two : ‖d i‖ ^ 2 + ‖d j‖ ^ 2 ≤ mass d := by
      rw [mass, ← sum_pair hij.ne (f := fun k => ‖d k‖ ^ 2)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    have par : ‖d i - d j‖ ^ 2 ≤ 2 * (‖d i‖ ^ 2 + ‖d j‖ ^ 2) := by
      have := parallelogram_law_with_norm ℝ (d i) (d j)
      nlinarith [mul_self_nonneg ‖d i + d j‖]
    have e : ‖Y i - Y j‖ ^ 2 = ‖X i - X j‖ ^ 2 + 2 * ⟪X i - X j, d i - d j⟫ + ‖d i - d j‖ ^ 2 := by
      rw [vy, norm_add_sq_real]
    have tri : (‖Y i - Y j‖ - ‖X i - X j‖) ^ 2 ≤ ‖d i - d j‖ ^ 2 := by
      have t := abs_norm_sub_norm_le (Y i - Y j) (X i - X j)
      rw [vy, add_sub_cancel_left, ← vy] at t
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) t 2
    have B := sl ‖Y i - Y j‖ (‖d i - d j‖ ^ 2) (‖d i‖ ^ 2 + ‖d j‖ ^ 2 - ‖d i - d j‖ ^ 2 / 2) h1 h2 tri
      (by linarith) (by linarith)
    have ep : (‖Y i - Y j‖ ^ 2 - chord X i j ^ 2 - ‖d i - d j‖ ^ 2) / 2 = ⟪X i - X j, d i - d j⟫ := by
      rw [e, chord]; ring
    rw [ep] at B
    refine B.trans (le_of_eq ?_)
    have ip : ⟪Y i - Y j, d i - d j⟫ = ⟪X i - X j, d i - d j⟫ + ‖d i - d j‖ ^ 2 := by
      rw [vy, inner_add_left, real_inner_self_eq_norm_sq]
    rw [ip, truth, chord, sub_add_cancel]
  exact low

namespace Cert
open CAP.PSD

/-- **All checks of a certificate with copies**: as `TabOk`, with the linear form `E`. -/
structure TabN (D : Dat) (E : ℕ) (P : Params) (cols g n m : ℕ) (R2 : ℝ) (lo hi : ℕ → ℕ) : Prop where
  ok : D.Ok
  pn : P.n = 225
  pw : D.W.w = P.w ∧ D.W.a = P.a
  mix : ∀ i j : Fin 25, i < j → mixN D E i j = true
  one : ∀ i : Fin 25, oneN D E i = true
  psd : check P D.rows cols = true
  unit : ∀ i : Fin 25, unitOk D i = true
  cho : ∀ i j : Fin 25, i < j → chordOk D i j = true
  lt : ∀ i j : Fin 25, i < j → cls D i j < n
  cl : ClassOk D g n R2 lo hi
  win : WinsOk D n hi
  r2 : R2 ≤ 1 / 2
  R2 : R2 * 2 ^ 16 ≤ D.R2
  mom : momOk D m = true

namespace TabN
variable {D : Dat} {E : ℕ} {P : Params} {cols g n m : ℕ} {R2 : ℝ} {lo hi : ℕ → ℕ}

theorem norm (K : TabN D E P cols g n m R2 lo hi) (i : Fin 25) : ‖tabC D i‖ = 1 := tab_unit (K.unit i)
theorem frame (K : TabN D E P cols g n m R2 lo hi) : Frame (m / 1000) (tabC D) := tab_frame K.unit K.mom

/-- **The comparison** of an aligned stationary configuration with the table. -/
theorem compare (K : TabN D E P cols g n m R2 lo hi) {Y : Config} (hY : ∀ i, ‖Y i‖ = 1) (sy : stationary Y)
    (G : Gauge (tabC D) (Y - tabC D)) (hR : mass (Y - tabC D) ≤ R2)
    (hw : ∀ i j : Fin 25, i < j → (lo (cls D i j) : ℝ) / 10000 ≤ chord Y i j ∧ chord Y i j ≤ (hi (cls D i j) : ℝ) / 10000) :
    (TabOk.lam D - linN (linV E) (Y - tabC D)) * mass (Y - tabC D) ≤ (1 + 2 * (g / 100 : ℝ)) * (energy Y - energy (tabC D)) +
      TabOk.pen D * soft (softV D) (Y - tabC D) - (1 + (g / 100 : ℝ)) * ∑ i, ⟪force (tabC D) i, (Y - tabC D) i⟫ := by
  have c := fun (i j : Fin 25) (h : i < j) => chord_in (K.unit i) (K.unit j) (K.cho i j h)
  have low := table_low K.norm hY sy hR (wf D) (c := fun _ _ => 0) (lo := fun i j => (lo (cls D i j) : ℝ) / 10000) (hi := fun i j => (hi (cls D i j) : ℝ) / 10000)
    (fun i j h => ⟨(hw i j h).1, (hw i j h).2, (K.cl _ (K.lt i j h) _ (c i j h).1 (c i j h).2).toC⟩)
  have pos := posN_ok K.ok K.pn K.pw K.mix K.one K.psd K.norm (fun i => tab_close (K.unit i))
    (fun i j h => winOk_sound (K.win _ (K.lt i j h)) (c i j h).1) K.r2 K.R2 (Y - tabC D) (fun i => by rw [Pi.sub_apply, add_sub_cancel]; exact hY i) G hR
    fun i j hij => by
      have h := (hw i j hij).2
      rwa [chord, show Y i - Y j = tabC D i - tabC D j + ((Y - tabC D) i - (Y - tabC D) j) by simp only [Pi.sub_apply]; abel] at h
  have z : pairSum (fun _ _ : Fin 25 => (0 : ℝ)) = 0 := by unfold pairSum; simp
  rw [z] at low
  unfold TabOk.lam TabOk.pen
  linarith

/-- **The comparison** of any stationary configuration near the table: after a rotation, which does not increase the distance. -/
theorem near (K : TabN D E P cols g n m R2 lo hi) {Y : Config} (hY : ∀ i, ‖Y i‖ = 1) (sy : stationary Y)
    (hR : mass (Y - tabC D) ≤ R2)
    (hw : ∀ i j : Fin 25, i < j → (lo (cls D i j) : ℝ) / 10000 ≤ chord Y i j ∧ chord Y i j ≤ (hi (cls D i j) : ℝ) / 10000) :
    ∃ Q : V ≃ₗᵢ[ℝ] V, Gauge (tabC D) (Q ∘ Y - tabC D) ∧ mass (Q ∘ Y - tabC D) ≤ mass (Y - tabC D) ∧
      (TabOk.lam D - linN (linV E) (Q ∘ Y - tabC D)) * mass (Q ∘ Y - tabC D) ≤ (1 + 2 * (g / 100 : ℝ)) * (energy Y - energy (tabC D)) +
        TabOk.pen D * soft (softV D) (Q ∘ Y - tabC D) - (1 + (g / 100 : ℝ)) * ∑ i, ⟪force (tabC D) i, (Q ∘ Y - tabC D) i⟫ := by
  obtain ⟨Q, G, l⟩ := align_near K.norm hY
  refine ⟨Q, G, l, ?_⟩
  have h := K.compare (Y := Q ∘ Y) (fun i => by rw [Function.comp_apply, Q.norm_map, hY]) (stationary_map sy Q) G (l.trans hR)
    fun i j h => by rw [chord_map]; exact hw i j h
  rwa [energy_map] at h
end TabN
end Cert
end T25.Ref
#print axioms T25.Ref.Cert.TabN.near
