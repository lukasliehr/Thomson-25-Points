import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import T25.Final
import T25.Polyhedron

/-!
# The Thomson problem for 25 points

The Thomson problem asks for the configurations of `N` points on the unit sphere of `ℝ³` that
minimize the Coulomb energy, the sum of the reciprocal distances over all pairs of points.
This file states its solution for `N = 25`: the minimizer is unique up to orthogonal transformations
and relabelling of the points, and its only symmetry besides the identity is the reflection in a
plane. Five of its points lie in this plane, and the other twenty form ten pairs of mirror images.
Its convex hull is a polyhedron with 68 edges and 45 faces, 44 triangles and one quadrilateral.

The definitions and the statement are those of `Showcase.lean`; the proof follows after them.
-/

noncomputable section

namespace Thomson25

open Real

/-! ## Configurations and Coulomb energy -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Twenty-five distinct points on the unit sphere. -/
def IsConfiguration (Y : Fin 25 → Point) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

/-- The Coulomb energy, summed over the 300 unordered pairs of points.
(For two equal points Lean evaluates `1 / 0` to `0`; the theorem below concerns configurations
of distinct points only.) -/
def E (Y : Fin 25 → Point) : ℝ :=
  ∑ i : Fin 25, ∑ j : Fin 25 with i < j, 1 / ‖Y i - Y j‖

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels.
Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that is, of
the orthogonal transformations, and `Equiv.Perm (Fin 25)` is the type of the permutations of the
labels `0, …, 24`. -/
def Congruent (Y Z : Fin 25 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 25)),
    ∀ i, Y i = U (Z (σ i))

/-- `Z` is a configuration that attains the global minimum of the energy, and equality occurs
exactly at its congruent copies. -/
def IsUniqueMinimizer (Z : Fin 25 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    E Z ≤ E Y ∧ (E Y = E Z ↔ Congruent Y Z)

/-! ## Five points in a plane and ten pairs of mirror images -/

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

/-- `p` is a critical point: every `p k` differs from `centre k` by at most `10⁻⁶`, and the
twenty-four partial derivatives of the energy `E (X q)` vanish at `q = p`. Here
`Function.update p k t` is the family `p` with `t` in the place of `p k`, and `HasDerivAt f 0 a` says
that the function `f` has the derivative `0` at `a`. -/
def IsCriticalPoint (p : Fin 24 → ℝ) : Prop :=
  (∀ k, |p k - centre k| ≤ 1 / 10 ^ 6) ∧
    ∀ k, HasDerivAt (fun t => E (X (Function.update p k t))) 0 (p k)

/-! ## The symmetry group -/

/-- The reflection in the plane `z = 0`. -/
def reflection (v : Point) : Point :=
  !₂[v 0, v 1, -v 2]

/-- The map `f` of `ℝ³` carries the set of the points of `Z` onto itself. Here `Set.range Z` is the set `{Z 0, …, Z 24}` of the points of `Z`, and
`f '' S` is the image of the set `S` under `f`. -/
def IsSymmetry (f : Point → Point) (Z : Fin 25 → Point) : Prop :=
  f '' Set.range Z = Set.range Z

/-- The symmetry group of `Z` has two elements, the identity and the reflection in the plane
`z = 0`. Here `⇑U` is the orthogonal transformation `U` as a map of `ℝ³`. -/
def HasOnlyMirrorSymmetry (Z : Fin 25 → Point) : Prop :=
  IsSymmetry reflection Z ∧
    ∀ U : Point ≃ₗᵢ[ℝ] Point, IsSymmetry U Z → ⇑U = id ∨ ⇑U = reflection

/-! ## The polyhedron -/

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

/-! ## The main theorem -/

/-- Decimal numbers with 100 decimal places, which approximate the twenty-four parameters of the
theorem from below. -/
def p₀ : Fin 24 → ℝ :=
  ![-1.4413249701139927010061814017228905893519266360260802395468440311909173583769567454671348863870309645,
    2.2736300246702851473889268620004874180675628906318611043662379084796830841266556588238263645253280259,
    1.1960523569732055835950404223931843451324744126383800866434078999055376316218218649279135954531449194,
    0.3322102752411282517269931643976089585335305697219337478977288165777459224461350049696593957452085344,
    -0.7389821303088991434901512460131159101232943638816839963942693783294641740464015572063588344903707398,
    -0.4085595509968428866823505590771974687087998382663208780099997389646217817945048748633880843605544654,
    -1.1861323171498158943211766843583259795165165326526941548271033918757775445118250421714379923786112831,
    -2.4788616596456143122660301436689022701421494667076178531833197281598544800809981717642754467650306080,
    1.8366955278848899224193121859333058656485342024923091064747109814316070321178440632729487636145684760,
    -1.3009723880657673990726898026169507846425145651736373728288253652614978263235350045555826657723988445,
    0.2015861741459205451068970687002923057178467249754374190000766588080228095042004383863784025549361813,
    -0.9437050501895223808447588120708068508216780986053494968658831934810108865000640196156166832181292511,
    0.1114508831204355168900561939581209716066598938555521457402666571366450172872601435334768402860637079,
    0.2198366362680335947771550788241713708121737459386395237137252535326046783976941489603653159592084792,
    -0.0567302650865064745070139527689215473136964076607166723753913747011581948798789170812100553521658771,
    -2.5277306098131125815427064231581078109418961309286558003100817175646059550683833032626869336356485574,
    0.5807455604663366236010098961208520262376614182749608150401546488919833005194450897508472382979875857,
    -0.4638955799565594969153114952253283725833163081516187193465425563580566534835387149694125429071876006,
    -0.3907450805949612509539675159519276162612601981552779408817682109825558557850067911031875652931599450,
    0.4029557376567360986872478878452726881505795731060515310948700821059841597778490249199231490184756253,
    0.3005644905274710050192278184108030506043570863091928150469775565521583698564280024454388084629057671,
    0.3893695591144256828891897423248184031242432481075269867951605817977509909690766847981645997097541501,
    1.1014977917531506420702323492230849347679952546807802745873125640493328572278119353930985015747990785,
    0.9200489317520723968162818719348058129634885814589141924754169934824291627948627890972191595161528790]

/-- A decimal number with 100 decimal places, which approximates the minimal energy from below. -/
def E₀ : ℝ :=
  243.8127602987657368684384355310735383966212386289047261265664351151468367706325255268141872307352005347

/-! ## The proof

The library `T25` proves the theorem for the configuration `T25.conf p` with the energy `T25.energy`.
The lemmas below translate the definitions of the library into those of this file. -/

/-- A direction in the notation of the library: every coordinate is divided by the length. -/
theorem direction_eq (x y z : ℝ) : direction x y z = WithLp.toLp 2 fun m : Fin 3 =>
    ![x, y, z] m / √(![x, y, z] 0 ^ 2 + ![x, y, z] 1 ^ 2 + ![x, y, z] 2 ^ 2) := by
  ext k
  fin_cases k <;> simp [direction] <;> ring_nf

/-- The configuration `X p` is the configuration `T25.conf p` of the proof. -/
theorem X_eq : X = T25.conf := by
  funext p i
  fin_cases i <;> exact direction_eq _ _ _

/-- The energy is the energy of the proof. -/
theorem E_eq : E = T25.energy := by
  funext Y
  simp only [E, T25.energy, Finset.sum_filter, one_div]

theorem centre_eq (k : Fin 24) : centre k = (![-1441325, 2273630, 1196052, 332210, -738982, -408560, -1186132, -2478862, 1836696, -1300972, 201586, -943705, 111451, 219837, -56730, -2527731, 580746, -463896, -390745, 402956, 300564, 389370, 1101498, 920049] : Fin 24 → ℝ) k / 10 ^ 6 := by
  fin_cases k <;> norm_num [centre]

theorem p₀_eq : p₀ = T25.p0 := by
  funext k
  fin_cases k <;> norm_num [p₀, T25.p0]

/-- The critical points are the critical points of the proof. -/
theorem isCriticalPoint_iff (p : Fin 24 → ℝ) : IsCriticalPoint p ↔ T25.Critical p := by
  have h : ∀ k, (fun t => E (X (Function.update p k t))) = fun t => T25.F (Function.update p k t) :=
    fun k => by rw [X_eq, E_eq]; rfl
  simp only [IsCriticalPoint, T25.Critical, h, centre_eq]

/-- The polyhedron, from the proof in the library. -/
theorem isPolyhedron {p : Fin 24 → ℝ} (h : IsCriticalPoint p) : IsPolyhedron (X p) :=
  T25.Shape.polyhedron h.1

/-- The symmetry group, from the statement in the library. -/
theorem symmetries {Z : Fin 25 → Point}
    (h : ∀ R : Point ≃ₗᵢ[ℝ] Point, Set.range (R ∘ Z) = Set.range Z ↔ T25.Symm2 R)
    (r : Point ≃ₗᵢ[ℝ] Point) (hr : ⇑r = reflection) : HasOnlyMirrorSymmetry Z := by
  constructor
  · rw [IsSymmetry, ← hr, ← Set.range_comp, h]
    exact ⟨-1, Or.inr rfl, fun v => by simp [hr, reflection]⟩
  · intro U hU
    rw [IsSymmetry, ← Set.range_comp, h] at hU
    obtain ⟨s, rfl | rfl, hv⟩ := hU
    · left; funext v; ext k; obtain ⟨h0, h1, h2⟩ := hv v; fin_cases k <;> simp_all
    · right; funext v; ext k; obtain ⟨h0, h1, h2⟩ := hv v; fin_cases k <;> simp_all [reflection]

/-- The reflection as an orthogonal transformation. -/
theorem exists_reflection : ∃ r : Point ≃ₗᵢ[ℝ] Point, ⇑r = reflection := by
  let l : Point →ₗ[ℝ] Point :=
    { toFun := reflection
      map_add' := fun v w => by ext k; fin_cases k <;> simp [reflection]; ring
      map_smul' := fun a v => by ext k; fin_cases k <;> simp [reflection] }
  have ll : l ∘ₗ l = LinearMap.id := by
    ext v k; fin_cases k <;> simp [l, reflection]
  refine ⟨⟨LinearEquiv.ofLinearMap l l ll ll, fun v => ?_⟩, rfl⟩
  simp [l, reflection, EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- **The Thomson problem for 25 points.** There are real numbers `p 0, …, p 23` with the following
properties.

* Every `p k` lies strictly between `p₀ k` and `p₀ k + 10⁻¹⁰⁰`.
* `p` is the only critical point: it is the only point `q` with `|q k - centre k| ≤ 10⁻⁶` for all `k`
  at which the partial derivatives of the energy `E (X q)` vanish. This determines the numbers.
* `X p` is a configuration of 25 distinct points on the unit sphere, every such configuration `Y`
  satisfies `E (X p) ≤ E Y`, and equality holds exactly when `Y` arises from `X p` by an orthogonal
  transformation and a relabelling of the points.
* The symmetry group of `X p` has two elements: the identity and the reflection in the plane
  `z = 0` are the only orthogonal transformations that map the set of the points onto itself.
* The convex hull of `X p` is a polyhedron with the 68 edges of the list `edges` and 45 faces: the 44
  triangles of the list `triangles` and the quadrilateral with the corners `0`, `21`, `11`, `22`.
* The minimal energy `E (X p)` lies strictly between `E₀` and `E₀ + 10⁻¹⁰⁰`, so that the digits of
  `E₀` are its first 100 decimal places.

Every minimizer arises from `X p` by an orthogonal transformation and a relabelling of the points, so
that its symmetry group and its convex hull arise from those of `X p` by the same transformation. -/
theorem thomson_25_points :
    ∃ p : Fin 24 → ℝ,
      (∀ k, p₀ k < p k ∧ p k < p₀ k + 1 / 10 ^ 100) ∧
      (∀ q, IsCriticalPoint q ↔ q = p) ∧
      IsUniqueMinimizer (X p) ∧
      HasOnlyMirrorSymmetry (X p) ∧
      IsPolyhedron (X p) ∧
      E₀ < E (X p) ∧ E (X p) < E₀ + 1 / 10 ^ 100 := by
  obtain ⟨p, hc, hu, hp, hE, hE', hX, hmin, hsym⟩ := T25.thomson25
  have eE : E₀ = T25.e0 := by norm_num [E₀, T25.e0]
  obtain ⟨r, hr⟩ := exists_reflection
  have hF : IsPolyhedron (T25.conf p) := X_eq ▸ isPolyhedron ((isCriticalPoint_iff p).2 hc)
  rw [p₀_eq, eE, E_eq, X_eq]
  refine ⟨p, hp, fun q => ?_, ⟨⟨hX.2, hX.1⟩, fun Y hY => ?_⟩, symmetries hsym r hr, hF, hE, hE'⟩
  · rw [isCriticalPoint_iff]
    exact ⟨hu q, by rintro rfl; exact hc⟩
  · rw [E_eq]
    exact hmin Y ⟨hY.2, hY.1⟩

end Thomson25

/-- info: 'Thomson25.thomson_25_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thomson25.thomson_25_points
