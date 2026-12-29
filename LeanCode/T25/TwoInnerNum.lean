import T25.FanPlane

/-! Two points cannot lie inside the same 3-cycle: numerical part. All estimates are crude, two such points would have a
distance below 0.3. -/

namespace T25.Fan
open scoped RealInnerProductSpace
noncomputable section

theorem cos_mid {s m t k : ℝ} (s0 : 0.80 ≤ s) (ms : m ≤ s) (m1 : m ^ 2 < 1) (t0 : 0 ≤ t) (t1 : t < 1)
    (h : k ^ 2 * (1 - t ^ 2) ≤ 0.80 ^ 2 - t ^ 2) :
    k * (Real.sqrt (1 - m ^ 2) * Real.sqrt (1 - t ^ 2)) ≤ s - m * t := by
  have gap : 0 ≤ s - m * t := by nlinarith [mul_le_mul_of_nonneg_right ms t0]
  have pm : 0 ≤ 1 - m ^ 2 := by linarith
  have pt : 0 ≤ 1 - t ^ 2 := by nlinarith
  refine abs_le_of_sq_le_sq' ?_ gap |>.2
  rw [mul_pow, mul_pow, Real.sq_sqrt pm, Real.sq_sqrt pt]
  have a : (s ^ 2 - t ^ 2) * (1 - m ^ 2) ≤ (s - m * t) ^ 2 := by nlinarith [sq_nonneg (t - s * m)]
  have ww : 0.80 ^ 2 ≤ s ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h pm, mul_le_mul_of_nonneg_right ww pm]

theorem inc_low {s m t : ℝ} (s0 : 0.80 ≤ s) (s1 : s < 1) (ms : m ≤ s) (m1 : m ^ 2 < 1) (t0 : 0 ≤ t) (t1 : t ≤ 0.83755) :
    0.3964 * (Real.sqrt (1 - m ^ 2) * Real.sqrt (1 - t ^ 2)) ≤ s - m * t := by
  rcases le_total (0.80 ^ 2) t with h | h
  · exact cos_near (by norm_num) s0 s1 ms m1 (by linarith) h (by linarith)
  · exact cos_mid s0 ms m1 t0 (by linarith) (by nlinarith)

theorem inc_far {s m t : ℝ} (s0 : 0.80 ≤ s) (ms : m ≤ s) (m1 : m ^ 2 < 1) (t0 : 0 ≤ t) (t1 : t ≤ 0.52) :
    0.71 * (Real.sqrt (1 - m ^ 2) * Real.sqrt (1 - t ^ 2)) ≤ s - m * t :=
  cos_mid s0 ms m1 t0 (by linarith) (by nlinarith)

/-- The bound for a plane that lies clearly above `l`. -/
theorem inc_high {s m t : ℝ} (s0 : 0.80 ≤ s) (ms : m ≤ 0.571 * s) (m1 : m ^ 2 < 1) (t0 : 0 ≤ t) (t1 : t < 1) :
    0.72 * (Real.sqrt (1 - m ^ 2) * Real.sqrt (1 - t ^ 2)) ≤ s - m * t := by
  have pm : 0 ≤ 1 - m ^ 2 := by linarith
  have pt : 0 ≤ 1 - t ^ 2 := by nlinarith
  have gap : 0 ≤ s - m * t := by
    rcases le_total m 0 with n | n
    · linarith [mul_nonneg (neg_nonneg.mpr n) t0]
    · linarith [mul_le_mul_of_nonneg_left t1.le n]
  refine abs_le_of_sq_le_sq' ?_ gap |>.2
  rw [mul_pow, mul_pow, Real.sq_sqrt pm, Real.sq_sqrt pt]
  rcases le_total m 0 with n | n
  · have a : s ≤ s - m * t := by linarith [mul_nonneg (neg_nonneg.mpr n) t0]
    have b : (0.80 : ℝ) ^ 2 ≤ (s - m * t) ^ 2 := pow_le_pow_left₀ (by norm_num) (s0.trans a) 2
    have c : (1 - m ^ 2) * (1 - t ^ 2) ≤ 1 := by nlinarith [sq_nonneg m, sq_nonneg t]
    linarith
  · have q0 : 0 < m ^ 2 + 0.72 ^ 2 * (1 - m ^ 2) := by nlinarith [sq_nonneg m]
    have mm : m ^ 2 ≤ (0.571 * s) ^ 2 := pow_le_pow_left₀ n ms 2
    have ss : (0.80 : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by norm_num) s0 2
    have d : 0 ≤ s ^ 2 - m ^ 2 - 0.72 ^ 2 * (1 - m ^ 2) := by linarith
    have e : (m ^ 2 + 0.72 ^ 2 * (1 - m ^ 2)) * ((s - m * t) ^ 2 - 0.72 ^ 2 * ((1 - m ^ 2) * (1 - t ^ 2))) =
        ((m ^ 2 + 0.72 ^ 2 * (1 - m ^ 2)) * t - s * m) ^ 2 + 0.72 ^ 2 * (1 - m ^ 2) * (s ^ 2 - m ^ 2 - 0.72 ^ 2 * (1 - m ^ 2)) := by ring
    have f : 0 ≤ (m ^ 2 + 0.72 ^ 2 * (1 - m ^ 2)) * ((s - m * t) ^ 2 - 0.72 ^ 2 * ((1 - m ^ 2) * (1 - t ^ 2))) := by
      rw [e]; exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) pm) d)
    linarith [(mul_nonneg_iff_of_pos_left q0).mp f]

end
end T25.Fan
