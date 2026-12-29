import T25.PolyhedronDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The polyhedron of the configuration

This file proves that the convex hull of `X p` has the 25 points of the configuration as vertices,
the 68 edges of the list `edges` and, as faces, the 44 triangles of the list `triangles` and the
quadrilateral with the corners `0`, `21`, `11`, `22` (`T25.Shape.polyhedron`). The proof uses only
that every `p k` differs from `centre k` by at most `10⁻⁶`.

1. The table `Z` contains the coordinates of the 25 points, multiplied by `1000` and rounded. The
   coordinates of `X p` differ from it by at most `1` (`near`).
2. The orientation of four points `i`, `j`, `k`, `l` is the determinant of the differences
   `j - i`, `k - i`, `l - i`. The integer `lower i j k l` is computed from the table and is a lower
   bound for it (`orient_pos`).
3. For each of the 44 triangles all other points lie on one side of its plane, so that it is a face.
   The points `0`, `22` and the points `21`, `11` are pairs of mirror images, so that the four points
   lie in one plane, and all other points lie on one side of it. Every edge and every point is the
   intersection of two of these 45 faces, and the sum of two supporting functions belongs to the
   intersection of two faces.
4. If `i` and `j` do not form an edge and are not opposite corners of the quadrilateral, then `j - i`
   is a combination with positive coefficients of three linearly independent differences `p - i`,
   `q - i`, `r - i`; the coefficients are quotients of orientations. So no face contains `i` and `j`.
   A face with two opposite corners of the quadrilateral contains its four corners, because the
   diagonals intersect, and no other point. Three points of which every two form an edge form one of
   the 44 triangles, and there are no four points of which every two form an edge. So there are no
   other faces.

The facts about the table and about the lists are finite; the kernel evaluates them.
-/

noncomputable section

namespace T25.Shape

namespace Poly

/-! ## The table of the coordinates -/

/-- The coordinates of the 25 points, multiplied by `1000` and rounded. -/
def Z : Fin 25 → Fin 3 → ℤ :=
  ![![-502, 792, -348], ![750, 208, -627], ![1000, 0, 0], ![-565, -312, 764], ![-406, -848, 342],
    ![746, -528, 406], ![145, -679, -720], ![145, -679, 720], ![111, 994, 0], ![-406, -848, -342],
    ![214, -55, -975], ![-909, 209, 360], ![746, -528, -406], ![-907, -421, 0], ![-341, 351, 872],
    ![288, -958, 0], ![-565, -312, -764], ![253, 716, -650], ![750, 208, 627], ![-341, 351, -872],
    ![253, 716, 650], ![-909, 209, -360], ![-502, 792, 348], ![736, 677, 0], ![214, -55, 975]]

/-- Bounds for `1 / √N`. -/
theorem inv_sqrt_bounds {N lo hi : ℝ} (hN : 0 < N) (hhi : 0 ≤ hi) (h1 : lo ^ 2 * N ≤ 1)
    (h2 : 1 ≤ hi ^ 2 * N) : lo ≤ (√N)⁻¹ ∧ (√N)⁻¹ ≤ hi := by
  rw [← Real.sqrt_inv]
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨hhi, ?_⟩⟩
  · rw [← one_div, le_div_iff₀ hN]
    exact h1
  · rw [← one_div, div_le_iff₀ hN]
    exact h2

/-- The square of a number that is near `x₀`. -/
theorem sq_near {x x₀ : ℝ} (h : |x - x₀| ≤ 1 / 10 ^ 6) (h0 : -3 ≤ x₀ ∧ x₀ ≤ 3) :
    |x ^ 2 - x₀ ^ 2| ≤ 7 / 10 ^ 6 := by
  have e : x ^ 2 - x₀ ^ 2 = (x - x₀) * (x + x₀) := by ring
  have h1 : |x + x₀| ≤ 7 := by
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1, h.2, h0.1, h0.2]
  rw [e, abs_mul]
  calc |x - x₀| * |x + x₀| ≤ 1 / 10 ^ 6 * 7 := mul_le_mul h h1 (abs_nonneg _) (by norm_num)
    _ = 7 / 10 ^ 6 := by norm_num

/-- If `(x, y, z)` is near `(x₀, y₀, z₀)` and `s` is near `1 / √(x₀² + y₀² + z₀²)`, then the
coordinates of `direction x y z`, multiplied by `1000`, are near the integers `a`, `b`, `c`. -/
theorem coords {x y z : ℝ} (x₀ y₀ z₀ s : ℝ) (a b c : ℤ) (hx : |x - x₀| ≤ 1 / 10 ^ 6)
    (hy : |y - y₀| ≤ 1 / 10 ^ 6) (hz : |z - z₀| ≤ 1 / 10 ^ 6) (h0 : 1 ≤ x ^ 2 + y ^ 2 + z ^ 2)
    (hb : (-3 ≤ x₀ ∧ x₀ ≤ 3) ∧ (-3 ≤ y₀ ∧ y₀ ≤ 3) ∧ (-3 ≤ z₀ ∧ z₀ ≤ 3)) (hs : 1 / 10 ^ 4 ≤ s)
    (h1 : (s - 1 / 10 ^ 4) ^ 2 * (x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2 + 21 / 10 ^ 6) ≤ 1)
    (h2 : 1 ≤ (s + 1 / 10 ^ 4) ^ 2 * (x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2 - 21 / 10 ^ 6))
    (h : (a - 0.6 ≤ 1000 * (s * x₀) ∧ 1000 * (s * x₀) ≤ a + 0.6) ∧
      (b - 0.6 ≤ 1000 * (s * y₀) ∧ 1000 * (s * y₀) ≤ b + 0.6) ∧
      (c - 0.6 ≤ 1000 * (s * z₀) ∧ 1000 * (s * z₀) ≤ c + 0.6)) (k : Fin 3) :
    |1000 * direction x y z k - ((![a, b, c] k : ℤ) : ℝ)| ≤ 1 := by
  have nx := abs_le.1 (sq_near hx hb.1)
  have ny := abs_le.1 (sq_near hy hb.2.1)
  have nz := abs_le.1 (sq_near hz hb.2.2)
  obtain ⟨M, hM⟩ : ∃ M, M = x ^ 2 + y ^ 2 + z ^ 2 := ⟨_, rfl⟩
  have M1 : M ≤ x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2 + 21 / 10 ^ 6 := by rw [hM]; linarith [nx.2, ny.2, nz.2]
  have M2 : x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2 - 21 / 10 ^ 6 ≤ M := by rw [hM]; linarith [nx.1, ny.1, nz.1]
  have t := inv_sqrt_bounds (N := M) (lo := s - 1 / 10 ^ 4) (hi := s + 1 / 10 ^ 4)
    (by rw [hM]; linarith) (by linarith)
    ((mul_le_mul_of_nonneg_left M1 (sq_nonneg _)).trans h1)
    (h2.trans (mul_le_mul_of_nonneg_left M2 (sq_nonneg _)))
  have t1 : (√M)⁻¹ ≤ 1 := by
    have h3 : (1 : ℝ) ≤ √M := Real.one_le_sqrt.2 (by rw [hM]; exact h0)
    exact inv_le_one_of_one_le₀ h3
  have t0 : 0 ≤ (√M)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  -- one coordinate
  have key : ∀ {v v₀ : ℝ} {m : ℤ}, |v - v₀| ≤ 1 / 10 ^ 6 → (-3 ≤ v₀ ∧ v₀ ≤ 3) →
      (m - 0.6 ≤ 1000 * (s * v₀) ∧ 1000 * (s * v₀) ≤ m + 0.6) → |1000 * ((√M)⁻¹ * v) - m| ≤ 1 := by
    intro v v₀ m hv hb hm
    have e1 : |(√M)⁻¹ * (v - v₀)| ≤ 1 * (1 / 10 ^ 6) := by
      rw [abs_mul, abs_of_nonneg t0]
      exact mul_le_mul t1 hv (abs_nonneg _) zero_le_one
    have e2 : |((√M)⁻¹ - s) * v₀| ≤ 1 / 10 ^ 4 * 3 := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.2 ⟨by linarith [t.1], by linarith [t.2]⟩) (abs_le.2 hb)
        (abs_nonneg _) (by norm_num)
    have e3 : 1000 * ((√M)⁻¹ * v) - m =
        1000 * ((√M)⁻¹ * (v - v₀)) + 1000 * (((√M)⁻¹ - s) * v₀) + (1000 * (s * v₀) - m) := by ring
    rw [abs_le] at e1 e2 ⊢
    rw [e3]
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, hm.1, hm.2]
  have e : ∀ v : ℝ, 1 / √(x ^ 2 + y ^ 2 + z ^ 2) * v = (√M)⁻¹ * v := fun v => by rw [hM, one_div]
  fin_cases k
  · simpa [direction, e, ← hM] using key hx hb.1 h.1
  · simpa [direction, e, ← hM] using key hy hb.2.1 h.2.1
  · simpa [direction, e, ← hM] using key hz hb.2.2 h.2.2

/-- The coordinates of `X p`, multiplied by `1000`, differ from the table by at most `1`. -/
theorem near {p : Fin 24 → ℝ} (hp : ∀ k, |p k - centre k| ≤ 1 / 10 ^ 6) (i : Fin 25) (k : Fin 3) :
    |1000 * X p i k - Z i k| ≤ 1 := by
  have same : ∀ {v : ℝ}, |v - v| ≤ 1 / 10 ^ 6 := fun {v} => by simp
  fin_cases i
  · exact coords (-1.441325) 2.273630 (-1) 0.348223 (-502) 792 (-348) (hp 0) (hp 1) same (by nlinarith [sq_nonneg (p 0 : ℝ), sq_nonneg (p 1 : ℝ)])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
  · exact coords 1.196052 0.332210 (-1) 0.627344 750 208 (-627) (hp 2) (hp 3) same (by nlinarith [sq_nonneg (p 2 : ℝ), sq_nonneg (p 3 : ℝ)])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
  · exact coords 1 0 0 1.000000 1000 0 0 same same same (by nlinarith [sq_nonneg (0 : ℝ), sq_nonneg (0 : ℝ)])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
  · exact coords (-0.738982) (-0.408560) 1 0.764046 (-565) (-312) 764 (hp 4) (hp 5) same (by nlinarith [sq_nonneg (p 4 : ℝ), sq_nonneg (p 5 : ℝ)])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
  · exact coords (-1.186132) (-2.478862) 1 0.341959 (-406) (-848) 342 (hp 6) (hp 7) same (by nlinarith [sq_nonneg (p 6 : ℝ), sq_nonneg (p 7 : ℝ)])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
  · exact coords 1.836696 (-1.300972) 1 0.406022 746 (-528) 406 (hp 8) (hp 9) same (by nlinarith [sq_nonneg (p 8 : ℝ), sq_nonneg (p 9 : ℝ)])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
  · exact coords 0.201586 (-0.943705) (-1) 0.719589 145 (-679) (-720) (hp 10) (hp 11) same (by nlinarith [sq_nonneg (p 10 : ℝ), sq_nonneg (p 11 : ℝ)])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
  · exact coords 0.201586 (-0.943705) 1 0.719589 145 (-679) 720 (hp 10) (hp 11) same (by nlinarith [sq_nonneg (p 10 : ℝ), sq_nonneg (p 11 : ℝ)])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
  · exact coords 0.111451 1 0 0.993847 111 994 0 (hp 12) same same (by nlinarith [sq_nonneg (p 12 : ℝ), sq_nonneg (0 : ℝ)])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
  · exact coords (-1.186132) (-2.478862) (-1) 0.341959 (-406) (-848) (-342) (hp 6) (hp 7) same (by nlinarith [sq_nonneg (p 6 : ℝ), sq_nonneg (p 7 : ℝ)])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
  · exact coords 0.219837 (-0.056730) (-1) 0.975182 214 (-55) (-975) (hp 13) (hp 14) same (by nlinarith [sq_nonneg (p 13 : ℝ), sq_nonneg (p 14 : ℝ)])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
  · exact coords (-2.527731) 0.580746 1 0.359752 (-909) 209 360 (hp 15) (hp 16) same (by nlinarith [sq_nonneg (p 15 : ℝ), sq_nonneg (p 16 : ℝ)])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
  · exact coords 1.836696 (-1.300972) (-1) 0.406022 746 (-528) (-406) (hp 8) (hp 9) same (by nlinarith [sq_nonneg (p 8 : ℝ), sq_nonneg (p 9 : ℝ)])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
  · exact coords (-1) (-0.463896) 0 0.907144 (-907) (-421) 0 same (hp 17) same (by nlinarith [sq_nonneg (0 : ℝ), sq_nonneg (p 17 : ℝ)])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
  · exact coords (-0.390745) 0.402956 1 0.872023 (-341) 351 872 (hp 18) (hp 19) same (by nlinarith [sq_nonneg (p 18 : ℝ), sq_nonneg (p 19 : ℝ)])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
  · exact coords 0.300564 (-1) 0 0.957677 288 (-958) 0 (hp 20) same same (by nlinarith [sq_nonneg (p 20 : ℝ), sq_nonneg (0 : ℝ)])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
  · exact coords (-0.738982) (-0.408560) (-1) 0.764046 (-565) (-312) (-764) (hp 4) (hp 5) same (by nlinarith [sq_nonneg (p 4 : ℝ), sq_nonneg (p 5 : ℝ)])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
  · exact coords 0.389370 1.101498 (-1) 0.650269 253 716 (-650) (hp 21) (hp 22) same (by nlinarith [sq_nonneg (p 21 : ℝ), sq_nonneg (p 22 : ℝ)])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
  · exact coords 1.196052 0.332210 1 0.627344 750 208 627 (hp 2) (hp 3) same (by nlinarith [sq_nonneg (p 2 : ℝ), sq_nonneg (p 3 : ℝ)])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
  · exact coords (-0.390745) 0.402956 (-1) 0.872023 (-341) 351 (-872) (hp 18) (hp 19) same (by nlinarith [sq_nonneg (p 18 : ℝ), sq_nonneg (p 19 : ℝ)])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
  · exact coords 0.389370 1.101498 1 0.650269 253 716 650 (hp 21) (hp 22) same (by nlinarith [sq_nonneg (p 21 : ℝ), sq_nonneg (p 22 : ℝ)])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
  · exact coords (-2.527731) 0.580746 (-1) 0.359752 (-909) 209 (-360) (hp 15) (hp 16) same (by nlinarith [sq_nonneg (p 15 : ℝ), sq_nonneg (p 16 : ℝ)])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
  · exact coords (-1.441325) 2.273630 1 0.348223 (-502) 792 348 (hp 0) (hp 1) same (by nlinarith [sq_nonneg (p 0 : ℝ), sq_nonneg (p 1 : ℝ)])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
  · exact coords 1 0.920049 0 0.735913 736 677 0 same (hp 23) same (by nlinarith [sq_nonneg (0 : ℝ), sq_nonneg (p 23 : ℝ)])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
  · exact coords 0.219837 (-0.056730) 1 0.975182 214 (-55) 975 (hp 13) (hp 14) same (by nlinarith [sq_nonneg (p 13 : ℝ), sq_nonneg (p 14 : ℝ)])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) k

/-- The points `22` and `21` are the mirror images of the points `0` and `11`. -/
def Mirror (P : Fin 25 → Point) : Prop :=
  (P 22 0 = P 0 0 ∧ P 22 1 = P 0 1 ∧ P 22 2 = -P 0 2) ∧
    (P 21 0 = P 11 0 ∧ P 21 1 = P 11 1 ∧ P 21 2 = -P 11 2)

theorem mirror (p : Fin 24 → ℝ) : Mirror (X p) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp [X, direction]

/-! ## Orientations -/

/-- The determinant of the matrix with the rows `(x₀, x₁, x₂)`, `(y₀, y₁, y₂)`, `(z₀, z₁, z₂)`. -/
def det (x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂ : ℝ) : ℝ :=
  x₀ * y₁ * z₂ + x₁ * y₂ * z₀ + x₂ * y₀ * z₁ +
    -x₀ * y₂ * z₁ + -x₁ * y₀ * z₂ + -x₂ * y₁ * z₀

/-- The orientation of the points `i`, `j`, `k`, `l` of `P`. -/
def orient (P : Fin 25 → Point) (i j k l : Fin 25) : ℝ :=
  det (P j 0 - P i 0) (P j 1 - P i 1) (P j 2 - P i 2) (P k 0 - P i 0) (P k 1 - P i 1)
    (P k 2 - P i 2) (P l 0 - P i 0) (P l 1 - P i 1) (P l 2 - P i 2)

/-- A lower bound for a product of three real numbers that differ from the integers `x`, `y`, `z` by
at most `2`. -/
def lowerProd (x y z : ℤ) : ℤ :=
  x * y * z - ((x.natAbs + 2) * (y.natAbs + 2) * (z.natAbs + 2) - x.natAbs * y.natAbs * z.natAbs)

/-- A lower bound for the determinant of a real matrix whose entries differ from the given integers
by at most `2`. -/
def lowerDet (x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂ : ℤ) : ℤ :=
  lowerProd x₀ y₁ z₂ + lowerProd x₁ y₂ z₀ + lowerProd x₂ y₀ z₁ +
    lowerProd (-x₀) y₂ z₁ + lowerProd (-x₁) y₀ z₂ + lowerProd (-x₂) y₁ z₀

/-- The table `Z` as one natural number, whose digits in base `4096` are the numbers
`Z i k + 1000`. -/
def packed : ℕ :=
  (List.finRange 25).foldr (fun i m => (List.finRange 3).foldr
    (fun k m => 4096 * m + (Z i k + 1000).toNat) m) 0

/-- The entry `Z i k` of the table, read from the number `packed`. -/
def coord (i : Fin 25) (k : Fin 3) : ℤ :=
  ((packed / 2 ^ (12 * (3 * i.val + k.val)) % 4096 : ℕ) : ℤ) - 1000

theorem coord_eq : ∀ i k, coord i k = Z i k := by
  decide +kernel

/-- A lower bound for `10 ^ 9` times the orientation of the points `i`, `j`, `k`, `l`, from the
table. -/
def lower (i j k l : Fin 25) : ℤ :=
  lowerDet (coord j 0 - coord i 0) (coord j 1 - coord i 1) (coord j 2 - coord i 2)
    (coord k 0 - coord i 0) (coord k 1 - coord i 1) (coord k 2 - coord i 2)
    (coord l 0 - coord i 0) (coord l 1 - coord i 1) (coord l 2 - coord i 2)

theorem lowerProd_le {u v w : ℝ} {x y z : ℤ} (hu : |u - x| ≤ 2) (hv : |v - y| ≤ 2)
    (hw : |w - z| ≤ 2) : (lowerProd x y z : ℝ) ≤ u * v * w := by
  have v1 : |v| ≤ |(y : ℝ)| + 2 := by linarith [abs_sub_abs_le_abs_sub v y]
  have w1 : |w| ≤ |(z : ℝ)| + 2 := by linarith [abs_sub_abs_le_abs_sub w z]
  have key : |u * v * w - x * y * z| ≤ (|(x : ℝ)| + 2) * (|(y : ℝ)| + 2) * (|(z : ℝ)| + 2) -
      |(x : ℝ)| * |(y : ℝ)| * |(z : ℝ)| := by
    calc |u * v * w - x * y * z|
        = |(u - x) * v * w + x * (v - y) * w + x * y * (w - z)| := by congr 1; ring
      _ ≤ |(u - x) * v * w| + |x * (v - y) * w| + |x * y * (w - z)| := abs_add_three _ _ _
      _ = |u - x| * |v| * |w| + |(x : ℝ)| * |v - y| * |w| + |(x : ℝ)| * |(y : ℝ)| * |w - z| := by
        simp only [abs_mul]
      _ ≤ 2 * (|(y : ℝ)| + 2) * (|(z : ℝ)| + 2) + |(x : ℝ)| * 2 * (|(z : ℝ)| + 2) +
          |(x : ℝ)| * |(y : ℝ)| * 2 := by gcongr
      _ = _ := by ring
  have h := (abs_le.1 key).1
  simp only [lowerProd, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_ofNat,
    Nat.cast_natAbs, Int.cast_abs, Int.cast_id]
  linarith

/-- If the lower bound from the table is positive, then the orientation is positive. -/
theorem orient_pos {P : Fin 25 → Point} (hP : ∀ i k, |1000 * P i k - Z i k| ≤ 1) {i j k l : Fin 25}
    (h : 0 < lower i j k l) : 0 < orient P i j k l := by
  have e : ∀ p m, |(1000 * P p m - 1000 * P i m) - ((Z p m - Z i m : ℤ) : ℝ)| ≤ 2 := by
    intro p m
    have h1 := abs_le.1 (hP p m)
    have h2 := abs_le.1 (hP i m)
    rw [Int.cast_sub, abs_le]
    constructor <;> linarith
  have e' : ∀ p m, |-(1000 * P p m - 1000 * P i m) - ((-(Z p m - Z i m) : ℤ) : ℝ)| ≤ 2 := by
    intro p m
    rw [Int.cast_neg, ← neg_sub', abs_neg]
    exact e p m
  have h0 : (0 : ℝ) < lower i j k l := by exact_mod_cast h
  have t1 := lowerProd_le (e j 0) (e k 1) (e l 2)
  have t2 := lowerProd_le (e j 1) (e k 2) (e l 0)
  have t3 := lowerProd_le (e j 2) (e k 0) (e l 1)
  have t4 := lowerProd_le (e' j 0) (e k 2) (e l 1)
  have t5 := lowerProd_le (e' j 1) (e k 0) (e l 2)
  have t6 := lowerProd_le (e' j 2) (e k 1) (e l 0)
  simp only [lower, lowerDet, coord_eq] at h0
  push_cast only [Int.cast_add] at h0
  have h1 : 0 < 1000 ^ 3 * orient P i j k l := by
    refine h0.trans_le ?_
    rw [orient, det]
    linarith
  exact (mul_pos_iff_of_pos_left (by norm_num)).1 h1

/-! ## Faces of a general family of 25 points -/

theorem inner_eq (u p : Point) : inner ℝ u p = u 0 * p 0 + u 1 * p 1 + u 2 * p 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

/-- The normal vector `(P k - P i) × (P j - P i)` of the plane of the points `i`, `j`, `k`. -/
def normal (P : Fin 25 → Point) (i j k : Fin 25) : Point :=
  !₂[(P k 1 - P i 1) * (P j 2 - P i 2) - (P k 2 - P i 2) * (P j 1 - P i 1),
    (P k 2 - P i 2) * (P j 0 - P i 0) - (P k 0 - P i 0) * (P j 2 - P i 2),
    (P k 0 - P i 0) * (P j 1 - P i 1) - (P k 1 - P i 1) * (P j 0 - P i 0)]

theorem inner_normal (P : Fin 25 → Point) (i j k l : Fin 25) :
    inner ℝ (normal P i j k) (P l) = inner ℝ (normal P i j k) (P i) - orient P i j k l := by
  rw [inner_eq, inner_eq, orient, det]
  simp only [normal, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- If the points of `S` lie in the plane of `i`, `j`, `k` and all other points on its positive side,
then `S` is a face. -/
theorem isFace_of_orient {P : Fin 25 → Point} {i j k : Fin 25} {S : Set (Fin 25)} (hi : i ∈ S)
    (h0 : ∀ l ∈ S, orient P i j k l = 0) (h : ∀ l, l ∈ S ∨ 0 < orient P i j k l)
    (ho : ∃ l, 0 < orient P i j k l) : IsFace P S := by
  refine ⟨⟨i, hi⟩, normal P i j k, inner ℝ (normal P i j k) (P i), ?_, fun l => ?_⟩
  · intro hu
    obtain ⟨l, hl⟩ := ho
    have e := inner_normal P i j k l
    rw [hu, inner_zero_left, inner_zero_left] at e
    linarith
  · rw [inner_normal P i j k l]
    rcases h l with hl | hl
    · simp [h0 l hl, hl]
    · exact ⟨by linarith, iff_of_false (by linarith) fun hS => hl.ne' (h0 l hS)⟩

theorem orient_self (P : Fin 25 → Point) (i j k : Fin 25) :
    orient P i j k i = 0 ∧ orient P i j k j = 0 ∧ orient P i j k k = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [orient, det] <;> ring

/-- The four corners of the quadrilateral lie in one plane. -/
theorem orient_quad {P : Fin 25 → Point} (hM : Mirror P) :
    orient P 0 21 11 22 = 0 ∧ orient P 0 11 21 22 = 0 := by
  obtain ⟨⟨a0, a1, a2⟩, b0, b1, b2⟩ := hM
  constructor <;> rw [orient, det, a0, a1, a2, b0, b1, b2] <;> ring

/-- A face that contains two opposite corners of the quadrilateral contains its four corners: the
two diagonals intersect. -/
theorem quad_of_diagonal {P : Fin 25 → Point} (hM : Mirror P) (h0 : P 0 2 < 0) (h1 : 0 < P 11 2)
    {S : Set (Fin 25)} (hS : IsFace P S) (h : (0 ∈ S ∧ 11 ∈ S) ∨ (21 ∈ S ∧ 22 ∈ S)) :
    0 ∈ S ∧ 21 ∈ S ∧ 11 ∈ S ∧ 22 ∈ S := by
  obtain ⟨⟨a0, a1, a2⟩, b0, b1, b2⟩ := hM
  obtain ⟨-, u, c, -, h'⟩ := hS
  have cross : P 11 2 * inner ℝ u (P 0) + -P 0 2 * inner ℝ u (P 11) =
      P 11 2 * inner ℝ u (P 22) + -P 0 2 * inner ℝ u (P 21) := by
    simp only [inner_eq, a0, a1, a2, b0, b1, b2]
    ring
  have two : ∀ {s t : ℝ}, s ≤ c → t ≤ c → P 11 2 * s + -P 0 2 * t = P 11 2 * c + -P 0 2 * c →
      s = c ∧ t = c := by
    intro s t hs ht e
    have e1 := mul_nonneg h1.le (sub_nonneg.2 hs)
    have e2 := mul_nonneg (neg_nonneg.2 h0.le) (sub_nonneg.2 ht)
    have e3 : P 11 2 * (c - s) = 0 := by linarith
    have e4 : -P 0 2 * (c - t) = 0 := by linarith
    have f1 := (mul_eq_zero.1 e3).resolve_left h1.ne'
    have f2 := (mul_eq_zero.1 e4).resolve_left (neg_pos.2 h0).ne'
    constructor <;> linarith
  rcases h with ⟨m0, m1⟩ | ⟨m0, m1⟩
  · rw [(h' 0).2.2 m0, (h' 11).2.2 m1] at cross
    obtain ⟨e1, e2⟩ := two (h' 22).1 (h' 21).1 cross.symm
    exact ⟨m0, (h' 21).2.1 e2, m1, (h' 22).2.1 e1⟩
  · rw [(h' 22).2.2 m1, (h' 21).2.2 m0] at cross
    obtain ⟨e1, e2⟩ := two (h' 0).1 (h' 11).1 cross
    exact ⟨(h' 0).2.1 e1, m0, (h' 11).2.1 e2, m1⟩

/-- The intersection of two faces, if it is not empty, is a face: the sum of two supporting
functions supports it. -/
theorem isFace_inter {P : Fin 25 → Point} {S T : Set (Fin 25)} (hS : IsFace P S) (hT : IsFace P T)
    (hne : (S ∩ T).Nonempty) (hu : ∃ i, i ∉ S) : IsFace P (S ∩ T) := by
  obtain ⟨-, u, c, -, h⟩ := hS
  obtain ⟨-, v, d, -, h'⟩ := hT
  refine ⟨hne, u + v, c + d, ?_, fun i => ?_⟩
  · intro h0
    obtain ⟨m, hm, hm'⟩ := hne
    obtain ⟨i, hi⟩ := hu
    have e : ∀ l, inner ℝ u (P l) + inner ℝ v (P l) = 0 := fun l => by
      rw [← inner_add_left, h0, inner_zero_left]
    have e1 := e m
    rw [(h m).2.2 hm, (h' m).2.2 hm'] at e1
    exact hi ((h i).2.1 (le_antisymm (h i).1 (by linarith [e i, (h' i).1])))
  · rw [inner_add_left, Set.mem_inter_iff, ← (h i).2, ← (h' i).2]
    have h1 := (h i).1
    have h2 := (h' i).1
    exact ⟨by linarith, fun e => ⟨by linarith, by linarith⟩, fun e => by rw [e.1, e.2]⟩

/-- If `j - i` is a combination with positive coefficients of the three linearly independent
differences `p - i`, `q - i`, `r - i`, then no face contains `i` and `j`. -/
theorem not_mem_of_orient {P : Fin 25 → Point} {i j p q r : Fin 25} (h0 : 0 < orient P i p q r)
    (h1 : 0 < orient P i j q r) (h2 : 0 < orient P i p j r) (h3 : 0 < orient P i p q j)
    {S : Set (Fin 25)} (hS : IsFace P S) (hi : i ∈ S) (hj : j ∈ S) : False := by
  obtain ⟨-, u, c, hu, h⟩ := hS
  have ei := (h i).2.2 hi
  have ej := (h j).2.2 hj
  have up := (h p).1
  have uq := (h q).1
  have ur := (h r).1
  rw [← ei] at ej up uq ur
  rw [inner_eq, inner_eq] at ej up uq ur
  -- Cramer's rule
  have cr : orient P i j q r * ((u 0 * P i 0 + u 1 * P i 1 + u 2 * P i 2) -
        (u 0 * P p 0 + u 1 * P p 1 + u 2 * P p 2)) +
      orient P i p j r * ((u 0 * P i 0 + u 1 * P i 1 + u 2 * P i 2) -
        (u 0 * P q 0 + u 1 * P q 1 + u 2 * P q 2)) +
      orient P i p q j * ((u 0 * P i 0 + u 1 * P i 1 + u 2 * P i 2) -
        (u 0 * P r 0 + u 1 * P r 1 + u 2 * P r 2)) = 0 := by
    have e : orient P i p q r * ((u 0 * P i 0 + u 1 * P i 1 + u 2 * P i 2) -
        (u 0 * P j 0 + u 1 * P j 1 + u 2 * P j 2)) = 0 := by rw [ej]; ring
    rw [← e]
    simp only [orient, det]
    ring
  have t1 := mul_nonneg h1.le (sub_nonneg.2 up)
  have t2 := mul_nonneg h2.le (sub_nonneg.2 uq)
  have t3 := mul_nonneg h3.le (sub_nonneg.2 ur)
  rw [add_eq_zero_iff_of_nonneg (add_nonneg t1 t2) t3, add_eq_zero_iff_of_nonneg t1 t2] at cr
  have z1 := (mul_eq_zero.1 cr.1.1).resolve_left h1.ne'
  have z2 := (mul_eq_zero.1 cr.1.2).resolve_left h2.ne'
  have z3 := (mul_eq_zero.1 cr.2).resolve_left h3.ne'
  -- the vector `u` is orthogonal to three linearly independent vectors
  refine hu ?_
  have k0 : orient P i p q r * u 0 = 0 := by
    rw [orient, det]
    linear_combination
      -((P q 1 - P i 1) * (P r 2 - P i 2) - (P q 2 - P i 2) * (P r 1 - P i 1)) * z1
      - ((P r 1 - P i 1) * (P p 2 - P i 2) - (P r 2 - P i 2) * (P p 1 - P i 1)) * z2
      - ((P p 1 - P i 1) * (P q 2 - P i 2) - (P p 2 - P i 2) * (P q 1 - P i 1)) * z3
  have k1 : orient P i p q r * u 1 = 0 := by
    rw [orient, det]
    linear_combination
      -((P q 2 - P i 2) * (P r 0 - P i 0) - (P q 0 - P i 0) * (P r 2 - P i 2)) * z1
      - ((P r 2 - P i 2) * (P p 0 - P i 0) - (P r 0 - P i 0) * (P p 2 - P i 2)) * z2
      - ((P p 2 - P i 2) * (P q 0 - P i 0) - (P p 0 - P i 0) * (P q 2 - P i 2)) * z3
  have k2 : orient P i p q r * u 2 = 0 := by
    rw [orient, det]
    linear_combination
      -((P q 0 - P i 0) * (P r 1 - P i 1) - (P q 1 - P i 1) * (P r 0 - P i 0)) * z1
      - ((P r 0 - P i 0) * (P p 1 - P i 1) - (P r 1 - P i 1) * (P p 0 - P i 0)) * z2
      - ((P p 0 - P i 0) * (P q 1 - P i 1) - (P p 1 - P i 1) * (P q 0 - P i 0)) * z3
  ext m
  fin_cases m
  · exact (mul_eq_zero.1 k0).resolve_left h0.ne'
  · exact (mul_eq_zero.1 k1).resolve_left h0.ne'
  · exact (mul_eq_zero.1 k2).resolve_left h0.ne'

/-! ## The finite facts about the table and the lists

The lists `edges` and `triangles` are coded by natural numbers, so that the kernel finds out quickly
whether a pair or a triple belongs to them. -/

/-- The number with the binary digit `1` at the places in the list `w`. -/
def bits (w : List ℕ) : ℕ := w.foldr (fun j m => 2 ^ j ||| m) 0

theorem testBit_bits (w : List ℕ) (j : ℕ) : (bits w).testBit j = true ↔ j ∈ w := by
  induction w with
  | nil => simp [bits]
  | cons i w ih =>
    change (2 ^ i ||| bits w).testBit j = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_iff,
      List.mem_cons, eq_comm]

/-- The list `edges` as a number: the pair `(i, j)` has the place `25 i + j`. -/
def edgeBits : ℕ := bits (edges.map fun e => 25 * e.1.val + e.2.val)

/-- The list `triangles` as a number: the triple `(i, j, k)` has the place `625 i + 25 j + k`. -/
def triangleBits : ℕ := bits (triangles.map fun t => 625 * t.1.val + 25 * t.2.1.val + t.2.2.val)

/-- The pair `(i, j)` belongs to the list `edges`. -/
def isEdge (i j : Fin 25) : Bool := edgeBits.testBit (25 * i.val + j.val)

/-- The triple `(i, j, k)` belongs to the list `triangles`. -/
def isTriangle (i j k : Fin 25) : Bool :=
  triangleBits.testBit (625 * i.val + 25 * j.val + k.val)

theorem isEdge_iff (i j : Fin 25) : isEdge i j = true ↔ (i, j) ∈ edges := by
  rw [isEdge, edgeBits, testBit_bits, List.mem_map]
  constructor
  · rintro ⟨⟨p, q⟩, h, e⟩
    have e' : 25 * p.val + q.val = 25 * i.val + j.val := e
    obtain rfl : p = i := Fin.ext (by omega)
    obtain rfl : q = j := Fin.ext (by omega)
    exact h
  · exact fun h => ⟨_, h, rfl⟩

theorem isTriangle_iff (i j k : Fin 25) : isTriangle i j k = true ↔ (i, j, k) ∈ triangles := by
  rw [isTriangle, triangleBits, testBit_bits, List.mem_map]
  constructor
  · rintro ⟨⟨p, q, r⟩, h, e⟩
    have e' : 625 * p.val + 25 * q.val + r.val = 625 * i.val + 25 * j.val + k.val := e
    obtain rfl : p = i := Fin.ext (by omega)
    obtain rfl : q = j := Fin.ext (by omega)
    obtain rfl : r = k := Fin.ext (by omega)
    exact h
  · exact fun h => ⟨_, h, rfl⟩

/-- The 45 faces, each given by the list of its corners. -/
def facets : List (List (Fin 25)) :=
  [0, 21, 11, 22] :: triangles.map fun t => [t.1, t.2.1, t.2.2]

/-- The corners of a face as a number. -/
def corners (w : List (Fin 25)) : ℕ := bits (w.map Fin.val)

theorem mem_corners (w : List (Fin 25)) (l : Fin 25) : (corners w).testBit l.val = true ↔ l ∈ w := by
  rw [corners, testBit_bits, List.mem_map]
  exact ⟨fun ⟨a, ha, e⟩ => Fin.ext e ▸ ha, fun h => ⟨l, h, rfl⟩⟩

/-- The integer `z` is positive. -/
def isPositive : ℤ → Bool
  | .ofNat n => Nat.blt 0 n
  | .negSucc _ => false

theorem isPositive_iff (z : ℤ) : isPositive z = true ↔ 0 < z := by
  cases z with
  | ofNat n => simp [isPositive]
  | negSucc n => simp [isPositive]

/-- The labels `0, …, 24`. -/
def labels : List (Fin 25) := List.finRange 25

/-- The number `lower i j k l` is positive for all labels `l` that are not in the list `w`. -/
def side (w : List (Fin 25)) (i j k : Fin 25) : Bool :=
  labels.all fun l => (corners w).testBit l || isPositive (lower i j k l)

theorem side_iff (w : List (Fin 25)) (i j k : Fin 25) :
    side w i j k = true ↔ ∀ l, l ∈ w ∨ 0 < lower i j k l := by
  simp only [side, List.all_eq_true, Bool.or_eq_true, isPositive_iff, labels, List.mem_finRange,
    true_imp_iff, mem_corners]

/-- For each of the 44 triangles all other points lie on one side of its plane. -/
theorem triangle_side : ∀ t ∈ triangles, side [t.1, t.2.1, t.2.2] t.1 t.2.1 t.2.2 = true ∨
    side [t.1, t.2.1, t.2.2] t.1 t.2.2 t.2.1 = true := by
  have h : (triangles.all fun t => side [t.1, t.2.1, t.2.2] t.1 t.2.1 t.2.2 ||
      side [t.1, t.2.1, t.2.2] t.1 t.2.2 t.2.1) = true := by
    decide +kernel
  simpa only [List.all_eq_true, Bool.or_eq_true] using h

/-- All points outside the quadrilateral lie on one side of its plane. -/
theorem quad_side : side [0, 21, 11, 22] 0 21 11 = true ∨ side [0, 21, 11, 22] 0 11 21 = true := by
  have h : (side [0, 21, 11, 22] 0 21 11 || side [0, 21, 11, 22] 0 11 21) = true := by
    decide +kernel
  simpa only [Bool.or_eq_true] using h

/-- Every face leaves out one of the points. -/
theorem facet_other : ∀ w ∈ facets, ∃ l : Fin 25, l ∉ w := by
  have h : (facets.all fun w => labels.any fun l => !(corners w).testBit l) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.any_eq_true, Bool.not_eq_true', labels, List.mem_finRange,
    true_and] at h
  intro w hw
  obtain ⟨l, hl⟩ := h w hw
  exact ⟨l, fun hl' => by rw [(mem_corners w l).2 hl'] at hl; exact absurd hl (by simp)⟩

/-- Every edge is the intersection of two of the faces. -/
theorem edge_inter : ∀ e ∈ edges, ∃ s ∈ facets, ∃ t ∈ facets,
    corners s &&& corners t = bits [e.1.val, e.2.val] := by
  have h : (edges.all fun e => facets.any fun s =>
      Nat.beq (corners s &&& bits [e.1.val, e.2.val]) (bits [e.1.val, e.2.val]) &&
        facets.any fun t => Nat.beq (corners s &&& corners t) (bits [e.1.val, e.2.val])) =
      true := by
    decide +kernel
  simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
  intro e he
  obtain ⟨s, hs, -, t, ht, h1⟩ := h e he
  exact ⟨s, hs, t, ht, h1⟩

/-- Every point is the intersection of two of the faces. -/
theorem vertex_inter : ∀ i : Fin 25, ∃ s ∈ facets, ∃ t ∈ facets,
    corners s &&& corners t = bits [i.val] := by
  have h : (labels.all fun i => facets.any fun s => facets.any fun t =>
      Nat.beq (corners s &&& corners t) (bits [i.val])) = true := by
    decide +kernel
  simpa only [List.all_eq_true, List.any_eq_true, Nat.beq_eq, labels, List.mem_finRange,
    true_imp_iff] using h

/-- The points that form an edge with the point `i`, in their cyclic order around `i`. -/
def neighbours : Fin 25 → List (Fin 25) :=
  ![[8, 17, 19, 21, 22], [2, 12, 10, 17, 23], [1, 23, 18, 5, 12], [4, 7, 24, 14, 11, 13],
    [3, 13, 9, 15, 7], [2, 18, 24, 7, 15, 12], [9, 16, 10, 12, 15], [3, 4, 15, 5, 24],
    [0, 22, 20, 23, 17], [4, 13, 16, 6, 15], [1, 12, 6, 16, 19, 17], [3, 14, 22, 21, 13],
    [1, 2, 5, 15, 6, 10], [3, 11, 21, 16, 9, 4], [3, 24, 20, 22, 11], [4, 9, 6, 12, 5, 7],
    [6, 9, 13, 21, 19, 10], [0, 8, 23, 1, 10, 19], [2, 23, 20, 24, 5], [0, 17, 10, 16, 21],
    [8, 22, 14, 24, 18, 23], [0, 19, 16, 13, 11], [0, 11, 14, 20, 8], [1, 17, 8, 20, 18, 2],
    [3, 7, 5, 18, 20, 14]]

/-- The pair `(i, j)` is one of the two diagonals of the quadrilateral. -/
def isDiagonal (i j : Fin 25) : Bool :=
  Nat.beq (25 * i.val + j.val) 11 || Nat.beq (25 * i.val + j.val) 547

theorem isDiagonal_iff (i j : Fin 25) :
    isDiagonal i j = true ↔ (i = 0 ∧ j = 11) ∨ (i = 21 ∧ j = 22) := by
  simp only [isDiagonal, Bool.or_eq_true, Nat.beq_eq, Fin.ext_iff]
  norm_num
  omega

/-- If `i < j` form neither an edge nor a diagonal of the quadrilateral, then `j - i` is a combination
with positive coefficients of the differences `p - i`, `q - i`, `r - i` for three neighbours `p`,
`q`, `r` of `i`. -/
theorem not_edge : ∀ i j : Fin 25, i < j → isEdge i j = true ∨ isDiagonal i j = true ∨
    ∃ p q r, 0 < lower i p q r ∧ 0 < lower i j q r ∧ 0 < lower i p j r ∧ 0 < lower i p q j := by
  have h : (labels.all fun i => labels.all fun j => !Nat.blt i j || (isEdge i j || (isDiagonal i j ||
      (neighbours i).any fun p => (neighbours i).any fun q => isPositive (lower i p q j) &&
        (neighbours i).any fun r => isPositive (lower i j q r) && (isPositive (lower i p j r) &&
          isPositive (lower i p q r))))) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    isPositive_iff, labels, List.mem_finRange, true_imp_iff] at h
  intro i j hij
  rcases h i j with h | h | h | ⟨p, -, q, -, h3, r, -, h1, h2, h0⟩
  · rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.blt_eq] at h
    exact absurd hij h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨p, q, r, h0, h1, h2, h3⟩)

/-- Three points of which every two form an edge form one of the triangles. -/
theorem three_edges : ∀ e ∈ edges, ∀ k, isEdge e.1 k = true → isEdge e.2 k = true →
    isTriangle e.1 e.2 k = true := by
  have h : (edges.all fun e => labels.all fun k =>
      !(isEdge e.1 k && isEdge e.2 k) || isTriangle e.1 e.2 k) = true := by
    decide +kernel
  intro e he k h1 h2
  simpa [h1, h2] using List.all_eq_true.1 (List.all_eq_true.1 h e he) k (List.mem_finRange k)

/-- There are no four points of which every two form an edge. -/
theorem four_edges : ∀ t ∈ triangles, ∀ l, isEdge t.1 l = true → isEdge t.2.1 l = true →
    isEdge t.2.2 l = false := by
  have h : (triangles.all fun t => labels.all fun l =>
      !(isEdge t.1 l && (isEdge t.2.1 l && isEdge t.2.2 l))) = true := by
    decide +kernel
  intro t ht l h1 h2
  simpa [h1, h2] using List.all_eq_true.1 (List.all_eq_true.1 h t ht) l (List.mem_finRange l)

/-- Every point outside the quadrilateral forms no edge with one of its corners. -/
theorem quad_far : ∀ m : Fin 25, m ∈ [0, 21, 11, 22] ∨
    ∃ q ∈ [0, 21, 11, 22], (m < q ∧ isEdge m q = false) ∨ (q < m ∧ isEdge q m = false) := by
  decide +kernel

end Poly

open Poly in
/-- **The polyhedron.** The faces of the convex hull of `X p` are the 25 points, the 68 edges and the
44 triangles of the lists and the quadrilateral `{0, 21, 11, 22}`, and no other sets. -/
theorem polyhedron {p : Fin 24 → ℝ} (hp : ∀ k, |p k - centre k| ≤ 1 / 10 ^ 6) :
    IsPolyhedron (X p) := by
  have hP := near hp
  have hM := mirror p
  generalize X p = P at hP hM
  -- the 45 sets are faces
  have facet : ∀ w ∈ facets, IsFace P {l | l ∈ w} := by
    intro w hw
    have all : ∀ i j k : Fin 25, i ∈ w → (∀ l ∈ w, orient P i j k l = 0) → side w i j k = true →
        IsFace P {l | l ∈ w} := by
      intro i j k hi h0 h
      rw [side_iff] at h
      obtain ⟨l, hl⟩ := facet_other w hw
      exact isFace_of_orient hi h0 (fun l => (h l).imp_right (orient_pos hP))
        ⟨l, orient_pos hP ((h l).resolve_left hl)⟩
    rw [facets, List.mem_cons, List.mem_map] at hw
    rcases hw with rfl | ⟨t, ht, rfl⟩
    · obtain ⟨q1, q2⟩ := orient_quad hM
      obtain ⟨z1, z2, z3⟩ := orient_self P 0 21 11
      obtain ⟨y1, y2, y3⟩ := orient_self P 0 11 21
      rcases quad_side with h | h
      · exact all 0 21 11 (by simp) (by simp [z1, z2, z3, q1]) h
      · exact all 0 11 21 (by simp) (by simp [y1, y2, y3, q2]) h
    · obtain ⟨z1, z2, z3⟩ := orient_self P t.1 t.2.1 t.2.2
      obtain ⟨y1, y2, y3⟩ := orient_self P t.1 t.2.2 t.2.1
      rcases triangle_side t ht with h | h
      · exact all t.1 t.2.1 t.2.2 (by simp) (by simp [z1, z2, z3]) h
      · exact all t.1 t.2.2 t.2.1 (by simp) (by simp [y1, y2, y3]) h
  -- so are the nonempty intersections of two of them
  have inter : ∀ s ∈ facets, ∀ t ∈ facets, ∀ w : List ℕ,
      corners s &&& corners t = bits w → ∀ S : Set (Fin 25), S.Nonempty →
      (∀ l : Fin 25, l ∈ S ↔ l.val ∈ w) → IsFace P S := by
    intro s hs t ht w h S hne hS
    have e : S = {l | l ∈ s} ∩ {l | l ∈ t} := by
      ext l
      rw [hS l, ← testBit_bits, ← h, Nat.testBit_and, Bool.and_eq_true, mem_corners, mem_corners]
      rfl
    rw [e] at hne ⊢
    exact isFace_inter (facet s hs) (facet t ht) hne (facet_other s hs)
  intro S
  constructor
  · intro hS
    -- two points of a face form an edge or a diagonal of the quadrilateral
    have adj' : ∀ i ∈ S, ∀ j ∈ S, i < j →
        (i, j) ∈ edges ∨ (i = 0 ∧ j = 11) ∨ (i = 21 ∧ j = 22) := by
      intro i hi j hj hij
      rcases not_edge i j hij with h | h | ⟨p, q, r, h0, h1, h2, h3⟩
      · exact Or.inl ((isEdge_iff i j).1 h)
      · exact Or.inr ((isDiagonal_iff i j).1 h)
      · exact (not_mem_of_orient (orient_pos hP h0) (orient_pos hP h1) (orient_pos hP h2)
          (orient_pos hP h3) hS hi hj).elim
    by_cases hd : (0 ∈ S ∧ 11 ∈ S) ∨ (21 ∈ S ∧ 22 ∈ S)
    · -- a face with a diagonal is the quadrilateral
      right; right; right
      have n0 : P 0 2 < 0 := by
        have h := (abs_le.1 (hP 0 2)).2
        have h' : ((Z 0 2 : ℤ) : ℝ) = -348 := by rw [show Z 0 2 = -348 from rfl]; norm_num
        rw [h'] at h
        linarith
      have n1 : 0 < P 11 2 := by
        have h := (abs_le.1 (hP 11 2)).1
        have h' : ((Z 11 2 : ℤ) : ℝ) = 360 := by rw [show Z 11 2 = 360 from rfl]; norm_num
        rw [h'] at h
        linarith
      obtain ⟨m0, m21, m11, m22⟩ := quad_of_diagonal hM n0 n1 hS hd
      have mem : ∀ q ∈ [(0 : Fin 25), 21, 11, 22], q ∈ S := by simp [m0, m21, m11, m22]
      ext m
      have e : m ∈ ({0, 21, 11, 22} : Set (Fin 25)) ↔ m ∈ [(0 : Fin 25), 21, 11, 22] := by simp
      rw [e]
      refine ⟨fun hm => ?_, mem m⟩
      rcases quad_far m with h | ⟨q, hq, ⟨h, h'⟩ | ⟨h, h'⟩⟩
      · exact h
      · rcases adj' m hm q (mem q hq) h with a | ⟨a, -⟩ | ⟨a, -⟩
        · rw [(isEdge_iff m q).2 a] at h'
          exact absurd h' (by simp)
        · simp [a]
        · simp [a]
      · rcases adj' q (mem q hq) m hm h with a | ⟨-, a⟩ | ⟨-, a⟩
        · rw [(isEdge_iff q m).2 a] at h'
          exact absurd h' (by simp)
        · simp [a]
        · simp [a]
    have adj : ∀ i ∈ S, ∀ j ∈ S, i < j → (i, j) ∈ edges := by
      intro i hi j hj hij
      rcases adj' i hi j hj hij with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact absurd (Or.inl ⟨hi, hj⟩) hd
      · exact absurd (Or.inr ⟨hi, hj⟩) hd
    -- the labels of the face in increasing order
    classical
    obtain ⟨w, hw, hs⟩ : ∃ w : List (Fin 25), w.Pairwise (· < ·) ∧ ∀ l, l ∈ S ↔ l ∈ w :=
      ⟨(List.finRange 25).filter (· ∈ S), (List.pairwise_lt_finRange 25).filter _, by simp⟩
    match w, hw, hs with
    | [], _, hs =>
      obtain ⟨i, hi⟩ := hS.1
      simpa using (hs i).1 hi
    | [i], _, hs => exact Or.inl ⟨i, by ext l; rw [hs]; simp⟩
    | [i, j], hw, hs =>
      have h1 : i < j := by simpa using hw
      exact Or.inr (Or.inl ⟨i, j, adj i ((hs i).2 (by simp)) j ((hs j).2 (by simp)) h1,
        by ext l; rw [hs]; simp⟩)
    | [i, j, k], hw, hs =>
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true] at hw
      have mi := (hs i).2 (by simp)
      have mj := (hs j).2 (by simp)
      have mk := (hs k).2 (by simp)
      have ht := three_edges (i, j) (adj i mi j mj hw.1.1) k
        ((isEdge_iff i k).2 (adj i mi k mk hw.1.2)) ((isEdge_iff j k).2 (adj j mj k mk hw.2))
      exact Or.inr (Or.inr (Or.inl
        ⟨i, j, k, (isTriangle_iff i j k).1 ht, by ext l; rw [hs]; simp⟩))
    | i :: j :: k :: m :: w, hw, hs =>
      simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hw
      have mi := (hs i).2 (by simp)
      have mj := (hs j).2 (by simp)
      have mk := (hs k).2 (by simp)
      have mm := (hs m).2 (by simp)
      have ht := three_edges (i, j) (adj i mi j mj hw.1.1) k
        ((isEdge_iff i k).2 (adj i mi k mk hw.1.2.1)) ((isEdge_iff j k).2 (adj j mj k mk hw.2.1.1))
      have hf := four_edges (i, j, k) ((isTriangle_iff i j k).1 ht) m
        ((isEdge_iff i m).2 (adj i mi m mm hw.1.2.2.1))
        ((isEdge_iff j m).2 (adj j mj m mm hw.2.1.2.1))
      exact absurd ((isEdge_iff k m).2 (adj k mk m mm hw.2.2.1.1)) (by simp [hf])
  · rintro (⟨i, rfl⟩ | ⟨i, j, h, rfl⟩ | ⟨i, j, k, h, rfl⟩ | rfl)
    · obtain ⟨s, hs, t, ht, h⟩ := vertex_inter i
      exact inter s hs t ht _ h _ ⟨i, rfl⟩ (by simp [Fin.ext_iff])
    · obtain ⟨s, hs, t, ht, h⟩ := edge_inter (i, j) h
      exact inter s hs t ht _ h _ ⟨i, by simp⟩ (by simp [Fin.ext_iff])
    · have h' := facet [i, j, k] (List.mem_cons_of_mem _ (List.mem_map.2 ⟨(i, j, k), h, rfl⟩))
      rwa [show ({i, j, k} : Set (Fin 25)) = {l | l ∈ [i, j, k]} by ext l; simp]
    · have h' := facet [0, 21, 11, 22] List.mem_cons_self
      rwa [show ({0, 21, 11, 22} : Set (Fin 25)) = {l | l ∈ [(0 : Fin 25), 21, 11, 22]} by ext l; simp]

end T25.Shape
