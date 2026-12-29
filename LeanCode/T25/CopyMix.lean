import T25.BallNear

/-! **Two copies together.** If a configuration is not nearer to the copy `C₁` nor to the copy `C₂`, then the weighted mean of the two inequalities is again an
inequality of a "copy" `C` (any centre near the mean) with a number `Q`: the squares cancel, the linear terms agree up to the rounding of `C`. So the kernel tests of
the leaves (`fst`, `nxt`, `endV`) use several copies in one step without any change. -/

namespace T25.Ref.Cell
open Finset CAP T25.Start T25.Ref.Cert

/-- `f 0 + … + f (n - 1)`. -/
def isum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => isum f n + f n
theorem isum_eq (f : ℕ → ℤ) (n : ℕ) : isum f n = ∑ r ∈ range n, f r := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

/-- One coordinate: the rounding of the linear term (a coordinate is at most 1) and the constant term. -/
def mixT (a b c₁ c₂ c : ℤ) : ℤ := 2097152 * |(a + b) * c - a * c₁ - b * c₂| + (a * c₁ ^ 2 + b * c₂ ^ 2 - (a + b) * c ^ 2)
/-- The test of a mean of two copies with the weights `a`, `b`. -/
def mixK (a b C₁ Q₁ C₂ Q₂ C Q : ℕ) : Bool :=
  Nat.ble 1 (a + b) && decide (isum (fun r => mixT a b (kz C₁ r) (kz C₂ r) (kz C r)) 75 + (a + b) * Q ≤ a * Q₁ + b * Q₂)

theorem abs_yc {Y : Config} (hY : ∀ i, ‖Y i‖ = 1) (r : ℕ) : |yc Y r| ≤ 1 := by
  unfold yc co
  set v := Y (Fin.ofNat 25 (r / 3)) with hv
  have h : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := norm_xyz v
  rw [hv, hY] at h
  refine abs_le_one_iff_mul_self_le_one.mpr ?_
  have a0 := sq_nonneg (v 0)
  have a1 := sq_nonneg (v 1)
  have a2 := sq_nonneg (v 2)
  have key : ∀ k : Fin 3, v k * v k ≤ 1 := by
    intro k
    fin_cases k
    · change v 0 * v 0 ≤ 1; nlinarith
    · change v 1 * v 1 ≤ 1; nlinarith
    · change v 2 * v 2 ≤ 1; nlinarith
  exact key _

theorem mix_one {y : ℝ} (hy : |y| ≤ 1) (a b c₁ c₂ c : ℤ) :
    (a : ℝ) * (y - c₁ / 2 ^ 20) ^ 2 + b * (y - c₂ / 2 ^ 20) ^ 2 - (a + b) * (y - c / 2 ^ 20) ^ 2 ≤ (mixT a b c₁ c₂ c : ℤ) / 2 ^ 40 := by
  unfold mixT
  push_cast
  have h : y * ((a + b) * c - a * c₁ - b * c₂) ≤ |((a : ℝ) + b) * c - a * c₁ - b * c₂| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hy
  have e : (a : ℝ) * (y - c₁ / 2 ^ 20) ^ 2 + b * (y - c₂ / 2 ^ 20) ^ 2 - (a + b) * (y - c / 2 ^ 20) ^ 2 =
      2 * (y * ((a + b) * c - a * c₁ - b * c₂)) / 2 ^ 20 + (a * c₁ ^ 2 + b * c₂ ^ 2 - (a + b) * c ^ 2) / 2 ^ 40 := by ring
  rw [e, add_div]
  refine add_le_add ?_ le_rfl
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [h]

variable {n : ℕ} {T : Tabs n} {t : Fin n}
/-- **The mean of two copies is a copy.** -/
theorem Copy.mix {S : SD} {a b C₁ Q₁ C₂ Q₂ C Q : ℕ} (h : mixK a b C₁ Q₁ C₂ Q₂ C Q = true) (h₁ : Copy T t S C₁ Q₁) (h₂ : Copy T t S C₂ Q₂) : Copy T t S C Q := by
  intro Y hY hn
  have p₁ := h₁ Y hY hn
  have p₂ := h₂ Y hY hn
  unfold mixK at h
  have h := Bool.and_eq_true_iff.mp h
  have w : 1 ≤ a + b := Nat.le_of_ble_eq_true h.1
  have k := of_decide_eq_true h.2
  rw [isum_eq] at k
  have k : ((∑ r ∈ range 75, mixT a b (kz C₁ r) (kz C₂ r) (kz C r) : ℤ) : ℝ) + (a + b) * Q ≤ a * Q₁ + b * Q₂ := by exact_mod_cast k
  unfold Pwr at p₁ p₂ ⊢
  have s := sum_le_sum fun r (_ : r ∈ range 75) => mix_one (abs_yc hY r) a b (kz C₁ r) (kz C₂ r) (kz C r)
  rw [← sum_div, ← Int.cast_sum, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at s
  push_cast at s k
  have w : (0 : ℝ) < a + b := by exact_mod_cast w
  have a0 : (0 : ℝ) ≤ a := by positivity
  have b0 : (0 : ℝ) ≤ b := by positivity
  have q₁ := mul_le_mul_of_nonneg_left p₁ a0
  have q₂ := mul_le_mul_of_nonneg_left p₂ b0
  have k := div_le_div_of_nonneg_right k (by positivity : (0 : ℝ) ≤ 2 ^ 40)
  refine le_of_mul_le_mul_left ?_ w
  rw [add_div] at k
  have e : ((a : ℝ) + b) * Q / 2 ^ 40 = (a + b) * (Q / 2 ^ 40) := by ring
  have e' : ((a : ℝ) * Q₁ + b * Q₂) / 2 ^ 40 = a * (Q₁ / 2 ^ 40) + b * (Q₂ / 2 ^ 40) := by ring
  rw [e, e'] at k
  nlinarith
end T25.Ref.Cell
#print axioms T25.Ref.Cell.Copy.mix
