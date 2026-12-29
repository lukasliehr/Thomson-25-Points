import T25.CpShell
import T25.BallTwo

/-! # Shells whose comparison is not the one of the list
The tables of the list `T` carry one comparison each. A shell of the table `t` may use any other comparison with the same centre. -/

namespace T25.Start
open T25 T25.Ref T25.Ref.Cert
variable {n : ℕ} {T : Tabs n} {t : Fin n}

theorem StepA.change {D : Dat} {hu : ∀ i : Fin 25, unitOk D i = true} (hD : D.x = (T.D t).x) {ρ : ℝ} : StepA (T.change t D hu) t ρ ↔ StepA T t ρ := by
  unfold StepA; rw [change_X hD]; exact Iff.rfl

/-- From the ball with the radius `r / 100000` to a ball with a square in units of `2 ^ (-20)`. -/
theorem BallAt.toA {r a : ℕ} (h : BallAt T t (((r : ℝ) / 100000) ^ 2)) (k : Nat.ble (Nat.mul a 10000000000) (Nat.mul (Nat.mul r r) 1048576) = true) : StepA T t ((a : ℝ) / 2 ^ 20) := by
  have k := Nat.le_of_ble_eq_true k
  have k : a * 10000000000 ≤ r * r * 1048576 := k
  have k : (a : ℝ) * 10000000000 ≤ r * r * 1048576 := by exact_mod_cast k
  refine StepA.mono (T := T) (t := t) h ?_
  rw [div_pow, div_le_div_iff₀ (by norm_num) (by norm_num)]
  nlinarith [k]

/-- The last shell gives the whole ball of the list. -/
theorem StepA.last {r b : ℕ} (h : StepA T t ((b : ℝ) / 2 ^ 20)) (hr : T.r t = r) (k : Nat.ble (Nat.mul (Nat.mul r r) 1048576) (Nat.mul b 10000000000) = true) : Glue.StepN T.X T.R t := by
  have k := Nat.le_of_ble_eq_true k
  have k : r * r * 1048576 ≤ b * 10000000000 := k
  have k : (r : ℝ) * r * 1048576 ≤ b * 10000000000 := by exact_mod_cast k
  refine StepA.toN (StepA.mono h ?_)
  unfold Tabs.R; rw [hr, div_pow, div_le_div_iff₀ (by norm_num) (by norm_num)]
  nlinarith [k]
end T25.Start
#print axioms T25.Start.StepA.change
#print axioms T25.Start.BallAt.toA
#print axioms T25.Start.StepA.last
