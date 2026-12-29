import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The configuration and its polyhedron: definitions

The definitions of `Showcase.lean` that concern the convex hull of the configuration `X p`, word for
word, but with fewer imports. `Polyhedron.lean` determines the convex hull of `X p`.
-/

noncomputable section

namespace T25.Shape

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- For `(x, y, z) ≠ 0` the point of the unit sphere in the direction of `(x, y, z)`: the vector
divided by its length `√(x² + y² + z²)`. Here `!₂[x, y, z]` is the Euclidean vector with coordinates
`(x, y, z)`. -/
def direction (x y z : ℝ) : Point :=
  (1 / √(x ^ 2 + y ^ 2 + z ^ 2)) • !₂[x, y, z]

/-- The twenty-five points `X p` of the unit sphere for twenty-four real numbers `p 0, …, p 23`. The
points `2`, `8`, `13`, `15` and `23` lie in the plane `z = 0`; the first of them is `(1, 0, 0)`, which
fixes the rotation about the third axis. The other twenty points form ten pairs in the directions
`(x, y, 1)` and `(x, y, -1)`, in this order with the labels `22, 0`; `18, 1`; `3, 16`; `4, 9`; `5, 12`;
`7, 6`; `24, 10`; `11, 21`; `14, 19` and `20, 17`. Here `![x₀, …, x₂₄]` is the family with the entries `x₀, …, x₂₄`. -/
def X (p : Fin 24 → ℝ) : Fin 25 → Point :=
  ![direction (p 0) (p 1) (-1), direction (p 2) (p 3) (-1), direction 1 0 0,
    direction (p 4) (p 5) 1, direction (p 6) (p 7) 1, direction (p 8) (p 9) 1,
    direction (p 10) (p 11) (-1), direction (p 10) (p 11) 1, direction (p 12) 1 0,
    direction (p 6) (p 7) (-1), direction (p 13) (p 14) (-1), direction (p 15) (p 16) 1,
    direction (p 8) (p 9) (-1), direction (-1) (p 17) 0, direction (p 18) (p 19) 1,
    direction (p 20) (-1) 0, direction (p 4) (p 5) (-1), direction (p 21) (p 22) (-1),
    direction (p 2) (p 3) 1, direction (p 18) (p 19) (-1), direction (p 21) (p 22) 1,
    direction (p 15) (p 16) (-1), direction (p 0) (p 1) 1, direction 1 (p 23) 0,
    direction (p 13) (p 14) 1]

/-- The centre of the box in the next definition. -/
def centre : Fin 24 → ℝ :=
  ![-1.441325, 2.273630, 1.196052, 0.332210, -0.738982, -0.408560,
    -1.186132, -2.478862, 1.836696, -1.300972, 0.201586, -0.943705,
    0.111451, 0.219837, -0.056730, -2.527731, 0.580746, -0.463896,
    -0.390745, 0.402956, 0.300564, 0.389370, 1.101498, 0.920049]

/-- The 68 edges of the polyhedron, as pairs of labels. -/
def edges : List (Fin 25 × Fin 25) :=
  [(0, 8), (0, 17), (0, 19), (0, 21), (0, 22), (1, 2), (1, 10), (1, 12), (1, 17), (1, 23), (2, 5),
   (2, 12), (2, 18), (2, 23), (3, 4), (3, 7), (3, 11), (3, 13), (3, 14), (3, 24), (4, 7), (4, 9),
   (4, 13), (4, 15), (5, 7), (5, 12), (5, 15), (5, 18), (5, 24), (6, 9), (6, 10), (6, 12), (6, 15),
   (6, 16), (7, 15), (7, 24), (8, 17), (8, 20), (8, 22), (8, 23), (9, 13), (9, 15), (9, 16),
   (10, 12), (10, 16), (10, 17), (10, 19), (11, 13), (11, 14), (11, 21), (11, 22), (12, 15),
   (13, 16), (13, 21), (14, 20), (14, 22), (14, 24), (16, 19), (16, 21), (17, 19), (17, 23),
   (18, 20), (18, 23), (18, 24), (19, 21), (20, 22), (20, 23), (20, 24)]

/-- The 44 triangular faces of the polyhedron, as triples of labels. -/
def triangles : List (Fin 25 × Fin 25 × Fin 25) :=
  [(0, 8, 17), (0, 8, 22), (0, 17, 19), (0, 19, 21), (1, 2, 12), (1, 2, 23), (1, 10, 12),
   (1, 10, 17), (1, 17, 23), (2, 5, 12), (2, 5, 18), (2, 18, 23), (3, 4, 7), (3, 4, 13),
   (3, 7, 24), (3, 11, 13), (3, 11, 14), (3, 14, 24), (4, 7, 15), (4, 9, 13), (4, 9, 15),
   (5, 7, 15), (5, 7, 24), (5, 12, 15), (5, 18, 24), (6, 9, 15), (6, 9, 16), (6, 10, 12),
   (6, 10, 16), (6, 12, 15), (8, 17, 23), (8, 20, 22), (8, 20, 23), (9, 13, 16), (10, 16, 19),
   (10, 17, 19), (11, 13, 21), (11, 14, 22), (13, 16, 21), (14, 20, 22), (14, 20, 24),
   (16, 19, 21), (18, 20, 23), (18, 20, 24)]

/-- The points of `Z` with a label in `S` form a face of the convex hull of `Z`: there is a plane
`⟨u, v⟩ = d` with all points of `Z` on one side, `⟨u, Z i⟩ ≤ d`, that contains the points with a
label in `S` and no other point of `Z`, and `S` is not empty. Here `inner ℝ u v` is the inner
product `⟨u, v⟩` of `ℝ³`. -/
def IsFace (Z : Fin 25 → Point) (S : Set (Fin 25)) : Prop :=
  S.Nonempty ∧ ∃ (u : Point) (d : ℝ), u ≠ 0 ∧
    ∀ i, inner ℝ u (Z i) ≤ d ∧ (inner ℝ u (Z i) = d ↔ i ∈ S)

/-- The convex hull of `Z` is a polyhedron with the 25 vertices `Z 0, …, Z 24`, the 68 edges of the
list `edges` and 45 faces, the 44 triangles of the list `triangles` and one quadrilateral, which has
the corners `0`, `21`, `11`, `22` in cyclic order: the faces of `Z` in the sense of `IsFace` are its
single points, the sets of the two lists and the set `{0, 21, 11, 22}`, and no other sets. -/
def IsPolyhedron (Z : Fin 25 → Point) : Prop :=
  ∀ S : Set (Fin 25), IsFace Z S ↔
    (∃ i, S = {i}) ∨ (∃ i j, (i, j) ∈ edges ∧ S = {i, j}) ∨
      (∃ i j k, (i, j, k) ∈ triangles ∧ S = {i, j, k}) ∨ S = {0, 21, 11, 22}

end T25.Shape
