# The Thomson problem for 25 points

> This repository is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**, led by Henry Cohn, Javier Gómez-Serrano, Liudmyla Kryvonos, Lukas Liehr, and Mitchell A. Taylor. The project homepage [lean-geometry.com](https://lean-geometry.com) provides links to various other repositories associated with the project.

This repository contains a Lean 4 formalization of the solution of the Thomson problem for
$N=25$ points on the sphere $S^2$. The main theorem says that the Coulomb energy has a minimizer,
that the minimizer is unique up to orthogonal transformations and relabelling of the points, that
it consists of five points in a plane and of ten pairs of mirror images with respect to this plane,
that the reflection in the plane is its only symmetry besides the identity, that its convex hull is
a polyhedron with 68 edges and 45 faces, 44 triangles and one quadrilateral, and where it lies: the
minimizer is determined by 24 numbers, which are given up to $10^{-100}$, and the minimal energy is
given up to $10^{-100}$.

Two parts of the theorem describe the shape of the minimizer. The first is its symmetry group, which
has only two elements, the identity and one reflection. The reflection fixes five points and
exchanges the other twenty in pairs. As the group contains a reflection, the minimizer is not
chiral: its mirror image arises from it by a rotation. The second part is the polyhedron: the points
are the vertices of a convex polyhedron with 68 edges and 45 faces, and the theorem lists the edges
and the faces. One face is a quadrilateral. Its corners are two of the pairs of mirror images, so
that it is an isosceles trapezoid, and the plane of symmetry cuts it in the middle. Fourteen of the
points have five neighbours, the other eleven have six.

![The minimizer for 25 points on the unit sphere, rotating about the axis perpendicular to its plane of symmetry.](Visualization/thomson-25-minimizer.svg)

## Preliminaries

For a configuration $Y=(y_0,\ldots,y_{24})$ of distinct points on $S^2$ let

```math
E(Y)=\sum_{0\le i\lt j\le 24}\frac{1}{\lVert y_i-y_j\rVert}.
```

For twenty-four real numbers $p=(p_0,\ldots,p_{23})$ let $X(p)=(x_0,\ldots,x_{24})$ be the following
twenty-five points of $S^2$. Each point is given by its direction: the point is the vector of the
table divided by its length.

| Points | Directions |
| --- | --- |
| $x_{22},x_0$ | $(p_0,p_1,1)$, $(p_0,p_1,-1)$ |
| $x_{18},x_1$ | $(p_2,p_3,1)$, $(p_2,p_3,-1)$ |
| $x_3,x_{16}$ | $(p_4,p_5,1)$, $(p_4,p_5,-1)$ |
| $x_4,x_9$ | $(p_6,p_7,1)$, $(p_6,p_7,-1)$ |
| $x_5,x_{12}$ | $(p_8,p_9,1)$, $(p_8,p_9,-1)$ |
| $x_7,x_6$ | $(p_{10},p_{11},1)$, $(p_{10},p_{11},-1)$ |
| $x_{24},x_{10}$ | $(p_{13},p_{14},1)$, $(p_{13},p_{14},-1)$ |
| $x_{11},x_{21}$ | $(p_{15},p_{16},1)$, $(p_{15},p_{16},-1)$ |
| $x_{14},x_{19}$ | $(p_{18},p_{19},1)$, $(p_{18},p_{19},-1)$ |
| $x_{20},x_{17}$ | $(p_{21},p_{22},1)$, $(p_{21},p_{22},-1)$ |
| $x_2,x_8,x_{13},x_{15},x_{23}$ | $(1,0,0)$, $(p_{12},1,0)$, $(-1,p_{17},0)$, $(p_{20},-1,0)$, $(1,p_{23},0)$ |

The five points of the last line lie in the plane $v_3=0$, and the reflection

```math
R(v_1,v_2,v_3)=(v_1,v_2,-v_3)
```

exchanges the two points of each of the other lines. The point $x_2=(1,0,0)$ fixes the rotation about
the third axis. Let $q_0,\ldots,q_{23}$ and $E_0$ be the following numbers. The theorem speaks of the
24 parameters in a box whose centre $c=(c_0,\ldots,c_{23})$ consists of the numbers $q_k$ rounded to
six decimal places.

```text
p₀  0 = -1.4413249701139927010061814017228905893519266360260802395468440311909173583769567454671348863870309645
p₀  1 =  2.2736300246702851473889268620004874180675628906318611043662379084796830841266556588238263645253280259
p₀  2 =  1.1960523569732055835950404223931843451324744126383800866434078999055376316218218649279135954531449194
p₀  3 =  0.3322102752411282517269931643976089585335305697219337478977288165777459224461350049696593957452085344
p₀  4 = -0.7389821303088991434901512460131159101232943638816839963942693783294641740464015572063588344903707398
p₀  5 = -0.4085595509968428866823505590771974687087998382663208780099997389646217817945048748633880843605544654
p₀  6 = -1.1861323171498158943211766843583259795165165326526941548271033918757775445118250421714379923786112831
p₀  7 = -2.4788616596456143122660301436689022701421494667076178531833197281598544800809981717642754467650306080
p₀  8 =  1.8366955278848899224193121859333058656485342024923091064747109814316070321178440632729487636145684760
p₀  9 = -1.3009723880657673990726898026169507846425145651736373728288253652614978263235350045555826657723988445
p₀ 10 =  0.2015861741459205451068970687002923057178467249754374190000766588080228095042004383863784025549361813
p₀ 11 = -0.9437050501895223808447588120708068508216780986053494968658831934810108865000640196156166832181292511
p₀ 12 =  0.1114508831204355168900561939581209716066598938555521457402666571366450172872601435334768402860637079
p₀ 13 =  0.2198366362680335947771550788241713708121737459386395237137252535326046783976941489603653159592084792
p₀ 14 = -0.0567302650865064745070139527689215473136964076607166723753913747011581948798789170812100553521658771
p₀ 15 = -2.5277306098131125815427064231581078109418961309286558003100817175646059550683833032626869336356485574
p₀ 16 =  0.5807455604663366236010098961208520262376614182749608150401546488919833005194450897508472382979875857
p₀ 17 = -0.4638955799565594969153114952253283725833163081516187193465425563580566534835387149694125429071876006
p₀ 18 = -0.3907450805949612509539675159519276162612601981552779408817682109825558557850067911031875652931599450
p₀ 19 =  0.4029557376567360986872478878452726881505795731060515310948700821059841597778490249199231490184756253
p₀ 20 =  0.3005644905274710050192278184108030506043570863091928150469775565521583698564280024454388084629057671
p₀ 21 =  0.3893695591144256828891897423248184031242432481075269867951605817977509909690766847981645997097541501
p₀ 22 =  1.1014977917531506420702323492230849347679952546807802745873125640493328572278119353930985015747990785
p₀ 23 =  0.9200489317520723968162818719348058129634885814589141924754169934824291627948627890972191595161528790
```

```math
\begin{aligned}
E_0&=243.81276029876573686843843553107353839662123862890472\\
&\qquad\,\,\,\,\,\,\,61265664351151468367706325255268141872307352005347.
\end{aligned}
```

The number $q_k$ is `p₀ k`. Every number has 100 decimal places.

## Formalized theorem

**Theorem.** There exist real numbers $p=(p_0,\ldots,p_{23})$ with

```math
q_k\lt p_k\lt q_k+10^{-100}\qquad(0\le k\le 23)
```

such that the configuration $X=X(p)$ has the following properties:

1. The point $p$ is the only critical point of the energy near these numbers: it is the only point $q$
   with $|q_k-c_k|\le10^{-6}$ for all $k$ at which the 24 partial derivatives of the function
   $q\mapsto E(X(q))$ vanish.
2. $X$ consists of 25 distinct points of $S^2$. Every configuration $Y$ of 25 distinct points on
   $S^2$ satisfies $E(Y)\ge E(X)$, with equality if and only if $Y$ arises from $X$ by an
   orthogonal transformation and a relabelling of the points.
3. The symmetry group of $X$ has two elements: the reflection $R$ maps the set
   $\lbrace x_0,\ldots,x_{24}\rbrace$ onto itself, and $R$ and the identity are the only orthogonal
   transformations of $\mathbb{R}^3$ with this property.
4. The convex hull of $X$ is a polyhedron with 25 vertices, 68 edges and 45 faces. Its faces are the
   44 triangles with the corners $x_i,x_j,x_k$ for the triples $(i,j,k)$ below and the quadrilateral
   with the corners $x_0,x_{21},x_{11},x_{22}$, in cyclic order, and its edges are the 68 sides of
   these faces. Precisely: if a plane has all points of $X$ on one side and contains at least one of
   them, then the points of $X$ in the plane are a single point, or the two end points of an edge, or
   the corners of a face; and every point, every edge and every face arises from such a plane.
5. The minimal energy satisfies $E_0\lt E(X)\lt E_0+10^{-100}$.

The 44 triples of the triangles are

```math
\begin{gathered}
(0,8,17),\ (0,8,22),\ (0,17,19),\ (0,19,21),\ (1,2,12),\ (1,2,23),\ (1,10,12),\\
(1,10,17),\ (1,17,23),\ (2,5,12),\ (2,5,18),\ (2,18,23),\ (3,4,7),\ (3,4,13),\\
(3,7,24),\ (3,11,13),\ (3,11,14),\ (3,14,24),\ (4,7,15),\ (4,9,13),\ (4,9,15),\\
(5,7,15),\ (5,7,24),\ (5,12,15),\ (5,18,24),\ (6,9,15),\ (6,9,16),\ (6,10,12),\\
(6,10,16),\ (6,12,15),\ (8,17,23),\ (8,20,22),\ (8,20,23),\ (9,13,16),\ (10,16,19),\\
(10,17,19),\ (11,13,21),\ (11,14,22),\ (13,16,21),\ (14,20,22),\ (14,20,24),\ (16,19,21),\\
(18,20,23),\ (18,20,24).
\end{gathered}
```

The first property determines $p$. The digits of $q_k$ are the first 100 decimal places of $p_k$ if
$p_k$ is positive, and $q_k$ is the number $p_k$ rounded down to 100 decimal places if it is negative.
By the second property every minimizer arises from $X$ by an orthogonal transformation $U$ and a
relabelling. So its symmetry group consists of the identity and the reflection $URU^{-1}$, and its
convex hull is a polyhedron with the same edges and faces after the relabelling. By the fifth property
the digits of $E_0$ are the first 100 decimal places of the minimal energy.

`thomson_25_points` is the Lean formulation of this theorem. The following declaration is from
[Showcase.lean](Showcase.lean), which contains all definitions that the statement uses and imports
only Mathlib.

```lean
theorem thomson_25_points :
    ∃ p : Fin 24 → ℝ,
      (∀ k, p₀ k < p k ∧ p k < p₀ k + 1 / 10 ^ 100) ∧
      (∀ q, IsCriticalPoint q ↔ q = p) ∧
      IsUniqueMinimizer (X p) ∧
      HasOnlyMirrorSymmetry (X p) ∧
      IsPolyhedron (X p) ∧
      E₀ < E (X p) ∧ E (X p) < E₀ + 1 / 10 ^ 100
```

The configuration `X p` is the table above, `centre` and `p₀` are the numbers $c_k$ and $q_k$, and `E`
is the energy. The first and the third property use the following definitions of the same file. Here
`Function.update p k t` is the family `p` with `t` in the place of `p k`, `HasDerivAt f 0 a` says that
the function `f` has the derivative $0$ at `a`, and `IsSymmetry f Z` says that `f` maps the set of the
points of `Z` onto itself. Lean numbers the points from 0 to 24, as above, and the coordinates from 0
to 2.

```lean
def IsCriticalPoint (p : Fin 24 → ℝ) : Prop :=
  (∀ k, |p k - centre k| ≤ 1 / 10 ^ 6) ∧
    ∀ k, HasDerivAt (fun t => E (X (Function.update p k t))) 0 (p k)

def reflection (v : Point) : Point :=
  !₂[v 0, v 1, -v 2]

def HasOnlyMirrorSymmetry (Z : Fin 25 → Point) : Prop :=
  IsSymmetry reflection Z ∧
    ∀ U : Point ≃ₗᵢ[ℝ] Point, IsSymmetry U Z → ⇑U = id ∨ ⇑U = reflection
```

The fourth property is the following definition, in which `edges` and `triangles` are the lists of the
68 pairs and of the 44 triples and `inner ℝ u p` is the inner product.

```lean
def IsFace (Z : Fin 25 → Point) (S : Set (Fin 25)) : Prop :=
  S.Nonempty ∧ ∃ (u : Point) (d : ℝ), u ≠ 0 ∧
    ∀ i, inner ℝ u (Z i) ≤ d ∧ (inner ℝ u (Z i) = d ↔ i ∈ S)

def IsPolyhedron (Z : Fin 25 → Point) : Prop :=
  ∀ S : Set (Fin 25), IsFace Z S ↔
    (∃ i, S = {i}) ∨ (∃ i j, (i, j) ∈ edges ∧ S = {i, j}) ∨
      (∃ i j k, (i, j, k) ∈ triangles ∧ S = {i, j, k}) ∨ S = {0, 21, 11, 22}
```

<table><tr><td>

**Dependencies:** The proof of `thomson_25_points` in
[Showcase_WithProofs.lean](Showcase_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither
`native_decide` nor `sorry`.

</td></tr></table>

## The ideas of the proof

The energy has a global minimizer $Y$, by compactness. The proof shows in two halves that $Y$ is $X$
up to an orthogonal transformation and a relabelling. The first half shows that $Y$ lies near one of
four explicit configurations with rounded coordinates: a copy of $X$ and three further
configurations that are numerically critical points of the energy, with energies slightly above
$E(X)$. The second half shows that the minimizers in the neighbourhoods of these four configurations
are congruent to $X$.

* **Distances.** Lower bounds for sums over all pairs of points, which come from spherical harmonics,
  are combined with the equations of equilibrium that every minimizer satisfies. They show that any
  two points of $Y$ have a distance of more than $0.57$, that every supporting plane of the convex
  hull has a distance of more than $0.8$ from the centre, and that two points at a distance of at most
  $0.94$ are always joined by an edge of the convex hull.
* **The convex hull as a triangulation.** The convex hull of $Y$, with its faces cut into triangles
  where necessary, is a triangulation of the sphere with 25 vertices, 69 edges and 46 faces. Its
  edges have a length of at most $1.2$, every cycle of three edges bounds a face, and every vertex has
  at least four neighbours. The quadrilateral of $X$ can be cut in two ways, and the two
  triangulations are mirror images of each other.
* **An energy bound for a triangulation.** For a fixed triangulation the energy is at least a sum
  over the faces, in which the term of a face depends only on its three sides. The angles of
  the spherical triangles at every vertex add up to $2\pi$, and multipliers for these equations and for
  the harmonic sums make the bound strong enough. The terms are bounded from below on a grid.
* **Classes of triangulations.** Let $n_4$ and $n_7$ be the numbers of the vertices with four and
  with seven neighbours. The bound excludes every triangulation with a vertex that has nine or more
  neighbours or with two vertices that have eight, and it leaves 52 pairs $(n_4,n_7)$ for the
  triangulations without a vertex of degree eight and 31 for those with one. In 74 of these 83 classes
  it also gives every vertex a price that depends on its degree and the degrees of its neighbours, and
  it limits the sum of the prices. In the other nine classes the search lists all triangulations with
  the given degrees.
* **The search.** A search builds the triangulations of the 83 classes face by face. Where there are
  prices, it leaves a branch as soon as they exceed the limit. Lean does not trust the program that
  found the steps: the kernel repeats every step. In the 47 largest classes, with
  3,300 million steps together, the kernel treats up to 2,048 branches at once: a number of
  65,536 bits contains one 32-bit entry of each branch, and one operation with such numbers does the
  same for all of them.
* **Single triangulations.** The lists of the 83 searches have 478,922 entries together, and some
  triangulations occur more than once. Energy bounds exclude all but 278 entries, which are 248
  different triangulations. Of these, 126 are excluded by bounds that are fitted to the single
  triangulation, if necessary after a distinction which edges are longer than $0.94$. For the other
  122 the ranges of the edge lengths are divided into 48,913 pieces. For every piece the energy
  bound shows that it contains no minimizer or that every minimizer in it lies near one of the four
  configurations.
* **The neighbourhoods of the four configurations.** Near means: after a relabelling, the sum over the
  pairs $i<j$ of the squares of the differences between the inner products $\langle y_i,y_j\rangle$ and
  those of the configuration is below a bound, which is less than $1.67$ for each of the four. The
  minimizer is compared with that copy of one of the four configurations that is nearest to it: an
  orthogonal map aligns the two, and the equations of equilibrium of the minimizer give a formula for
  the difference of the energies: a sum over the pairs of points and a small correction, because the
  four configurations are rounded. That the copy is the nearest one gives linear inequalities for the
  displacement, and they exclude the directions in which the energy hardly changes. Around each of the
  four configurations there is a small ball and a chain of shells. Certificates of positive
  semidefinite matrices show that a minimizer, moved to its nearest copy, lies in none of the shells
  and in none of the small balls except the one around $X$, and there it is congruent to $X$.
* **The configuration $X$.** On the box of the first property the energy is a strongly convex
  function of the 24 parameters, so it has at most one critical point there. A bound for the gradient
  shows that there is one, and interval arithmetic with integers gives its 100 decimal places. The
  symmetry group and the faces of the polyhedron follow from finite computations of the same kind.

The finite parts are certificates: exact data on which the Lean kernel evaluates a checker, with a
theorem that derives the mathematical statement from an accepted check.
[AnalyticArguments](AnalyticArguments) contains the complete proof.

## Lean entry points

- [Showcase.lean](Showcase.lean): the definitions and the statement of the theorem, with `sorry`
  in place of the proof. Mathlib is its only import.
- [Showcase_WithProofs.lean](Showcase_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms. The lemmas before the
  theorem translate the definitions of the statement into those of the library `T25`.
- [LeanCode/T25/Final.lean](LeanCode/T25/Final.lean): the end of the proof. `T25.thomson25` is the
  theorem without the polyhedron, in the notation of the library; its statement `T25.Thm25` is in
  [LeanCode/T25/RefStatement.lean](LeanCode/T25/RefStatement.lean). The file puts the 52 classes, the 31
  classes with a vertex of degree eight and the 248 single triangulations together.
- [LeanCode/T25/Balls45.lean](LeanCode/T25/Balls45.lean): the second half of the proof.
  `T25.Balls45.main` derives the theorem from the statements on the classes and on the 248
  triangulations.
- [LeanCode/T25/Interface.lean](LeanCode/T25/Interface.lean) and
  [LeanCode/T25/KnownAll.lean](LeanCode/T25/KnownAll.lean): the statements on the distances and on the
  convex hull of a minimizer, named `T25.S07` to `T25.S24c`, and the theorem `T25.known` that
  collects them.
- [LeanCode/T25/FaceHull.lean](LeanCode/T25/FaceHull.lean): the energy bound for a triangulation.
- [LeanCode/T25/LaneChainK.lean](LeanCode/T25/LaneChainK.lean),
  [LeanCode/T25/LaneChainM.lean](LeanCode/T25/LaneChainM.lean) and
  [LeanCode/T25/LaneChainP.lean](LeanCode/T25/LaneChainP.lean): the search with many branches at once.
  The second file defines the command `lane_chain`, which computes the states of a long search,
  cuts it into parts of at most 35 rounds and has every part checked by the kernel. With the third
  file the parts have at most 18 rounds, so that a module needs less memory.
- [LeanCode/T25/RefMain.lean](LeanCode/T25/RefMain.lean) and
  [LeanCode/T25/RefRoot.lean](LeanCode/T25/RefRoot.lean): the critical point with the 100 decimal
  places of the 24 numbers and the energy (`T25.S06_proof`) and its uniqueness.
- [LeanCode/T25/Minimizer.lean](LeanCode/T25/Minimizer.lean) and
  [LeanCode/T25/Stationary.lean](LeanCode/T25/Stationary.lean): existence of a minimizer
  (`T25.exists_minimizer`) and the equations of equilibrium at a minimizer
  (`T25.stationary_of_minimizes`).
- [LeanCode/T25/RefGroup.lean](LeanCode/T25/RefGroup.lean): the symmetry group.
- [LeanCode/T25/Polyhedron.lean](LeanCode/T25/Polyhedron.lean): the polyhedron.
  `T25.Shape.polyhedron` proves the statement on the faces for all $p$ in the box of the first
  property. It uses no certificate.
- [comparator.json](comparator.json): Comparator configuration for the theorem and its
  definitions in the two showcase files.

## Repository layout

| Path | Contents |
| --- | --- |
| [Showcase.lean](Showcase.lean) | The statement of the main theorem, self-contained on the basis of Mathlib. |
| [Showcase_WithProofs.lean](Showcase_WithProofs.lean) | The same statement with its proof. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the plan of the proof, the statements that Lean takes from the certificates, and the arguments that lead from them to the theorem, with the names of their Lean theorems. |
| [LeanCode](LeanCode) | The Lean code of the verification: checkers and their soundness theorems (`CAP`), the reader of hexadecimal numerals (`CAPNumeral`), and the proof for 25 points (`T25`): 814 modules with definitions, soundness theorems, analytic arguments and small certificates. |
| [Certificates](Certificates) | The description of the data of the certificates, the SHA-256 of all archives and modules, and the program that unpacks the data. The data are 13,377 further modules of the library `T25`. They are stored in 88 compressed archives (1,733 MB), the files of the release `certificates` of this repository. |
| [Visualization](Visualization) | The animation above, an SVG file of 331 kB, and the program that writes it. |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | The Lake project. They pin Lean 4.33.0 and the revision of Mathlib. |

## Building

The project uses Lean 4.33.0. The dependencies are pinned in
[lake-manifest.json](lake-manifest.json). To fetch and unpack the certificates and to compile both
showcase files with everything that they import, run

```sh
python3 Certificates/unpack.py
lake exe cache get
LEAN_NUM_THREADS=4 lake build
```

`Showcase.lean` produces one expected `sorry` warning. `Certificates/unpack.py` needs Python 3 with
xz support and the archives of the release `certificates` (1,733 MB). It downloads them with
the GitHub command line program `gh` (sign in once with `gh auth login`). Without `gh`, download the
files of the release in a browser into the folder `Certificates/archives`, or into another folder
that is then named with `--from FOLDER`. The program compares every archive with its SHA-256 before
it unpacks anything, writes the 13,377 data modules into `LeanCode/T25`, and compares all
14,205 modules of the three libraries with the SHA-256 values of
[Certificates/MANIFEST.sha256](Certificates/MANIFEST.sha256). The unpacked modules need 5,395
MB of disk space and the `.lake` directory, without Mathlib, 176 GB.

`lake build` compiles 14,205 modules of this repository and the two showcase files on top of
Mathlib, in about 139 hours of CPU time. `LEAN_NUM_THREADS` is the number of threads of Lake,
so at most that many modules are compiled at a time. The largest module, `T25.TwoNB1`, needs
7.9 GB of memory of its own. The compiled files of the modules that a module imports are mapped
into memory in addition, but the system can give this part back. By estimate, one module at a time
needs a machine with 16 GB of memory, and four at a time need 48 GB.