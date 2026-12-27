# Two entry tests from opposite diagonals

Let $P$ be the exact candidate reference in [the local projection test](../../arcglobal/ENTRY.md). In the native order of $P$, let $T$ be the 69 edges of map 60, catalog 430. For a labeled tuple $X$ put
$$
 b(X)=\max_{ij\in T}\big|\,|x_i-x_j|-|p_i-p_j|\,\big|.
$$

**A global minimizer belongs to the candidate orbit if either of these conditions holds.**

* Some labeling gives $b(X)\le .045$. No hull correspondence is needed.
* Some labeling gives map 60 as a hull triangulation and $b(X)\le .050$ in those labels.

These are sufficient conditions at the candidate end of [the earlier line test](../../lens/CORRIDOR.md). The line test also works for other centers. The new tests use the proved cutoffs in [arcglobal](../../arcglobal/README.md), independently of the larger radii in [wide](../../wide/README.md). They leave the global exclusion outside these boxes open.

Run the following from the root after the [19-map reduction](../../refined/README.md), the local and stationary inertia results, and their prerequisites.

~~~sh
python -B bridge/geometry/verify_box.py
~~~

Each row uses one witness. The numerator is on scale $2^{42}$ and the margin is rounded down relative to $U=243.8127603$.

| Witness | Width | Numerator | Margin | Triangle boxes | Nonedge intervals |
|---|---:|---:|---:|---:|---:|
| [Arbitrary labels](arbitrary.xz) | .045 | 1072300832766116 | .00022122 | 602,784 | 98,423 |
| [Map 60](candidate.xz) | .050 | 1072300358316081 | .00011334 | 778,922 | 99,691 |

## Pricing the opposite chord

The two triangles incident to an edge share a chord of length $a$. Call the distance between their far corners $D$. The new terms control both tails of $D$ while keeping the existing maxima in one or three variables. In particular a pairwise relaxation has to pay for a spread in $D$ even when it gets its mean right.

Use a frame along the sum and the difference of the two ends of the edge, with the smaller label first. Choose the sign of the unit normal so that the third coordinate of the far corner is positive for the face reading the two ends in increasing order. The other far corner is on the other side. With $\sigma=+1,-1$ respectively, use cyclic face order starting at the far corner, and sides $a,b,h$ opposite the three corners in this order. The far corner has coordinates
$$
 Y_\sigma=(u,v,n),\quad
 u=\frac{q+t}{\sqrt{4-a^2}},\quad
 v=\sigma\frac{t-q}{a},\quad
 n=\sigma\sqrt{1-u^2-v^2},\qquad
 q=1-b^2/2,\quad t=1-h^2/2.
$$
This follows by taking dot products with the two axes. Then $D=|Y_+-Y_-|$.

Choose any vector $R(a)$, scalar $w(a)$ and vector $C$ of norm at most one. Set
$$
 B_\sigma=|Y_\sigma-R(a)|,\qquad A_\sigma=\sigma C\cdot Y_\sigma.
$$
The triangle inequality and Cauchy–Schwarz give
$$
 B_++B_- -D\ge0,\qquad D-A_+-A_-\ge0 .
$$
For any constant $c$, two more nonnegative quantities are
$$
 2\sum_\sigma(B_\sigma-c/2)_+^2-(D-c)_+^2,\qquad
 2\sum_\sigma(c/2+\sigma w(a)-A_\sigma)_+^2-(c-D)_+^2 .
$$
Indeed the two shifts cancel and $(x+y)_+^2\le2x_+^2+2y_+^2$. The splitting point in the first inequality can also be varied with $a$ if the two parts still sum to $c$.

In the witnesses $R$ and $w$ are affine in $a-a_0$. The squares are used at three thresholds $c_0,c_0+.09,c_0-.09$. Each of the eight quantities has an independent nonnegative multiplier. Distribute the summands to the corresponding face and opposite pair in the functions maximized by the [spline comparison](../../consistency/README.md). The total added quantity is nonnegative, so the resulting lower bound remains valid. The same opposite pair can be used several times.

## Sharing one bound across different triangulations

For the arbitrary-label statement all but the three pairs $0$–$6$, $3$–$11$ and $22$–$23$ in $T$ must be hull edges. This follows by the [exposed-edge result](../../marked/README.md) at .925, using upper bounds on the measured chords. [support.py](support.py) uses the [existing embedding enumeration](../../lens/unlabelled.py) on the 19 maps. It checks every placement consistent with those 66 pairs. After pulling back the triangular faces there are eight possibilities, on IDs 56, 59 and 60. All arise from map 60 by changing a subset of the three diagonals above, to $1$–$5$, $10$–$12$ and $16$–$24$ respectively. The six affected triangles are distinct.

Replace all changed diagonals by their measured versions. To justify this as a **spherical triangulation**, consider one of these quadrilaterals. Its four points are in an open hemisphere centered on one end of the measured diagonal, since the three required chords are shorter than $\sqrt2$. Central projection onto its tangent plane turns minor arcs into segments. The two ends of the measured diagonal are on opposite sides of the actual diagonal by the original triangulation. We also need the converse.

Compute $u,v,|n|$ for each of the other two vertices in the measured edge frame. If they were on the same side, their chord would be the distance between these two triples with **both** third coordinates positive. The checker bounds it strictly below .5838 on a finite subdivision of the five measured intervals. This contradicts [separation](../../marked/README.md). It checks $n^2>0$ and the circumradius bound .607 for both new triangles on the same subdivision. Consequently the two diagonals intersect in their interiors after projection, so the quadrilateral is convex there. Substituting its diagonal preserves the spherical region and the sums of angles around every vertex. The opposite-side hypothesis used above holds on the resulting triangulation. The checker also retains $D\ge |n_+|+|n_-|$ for these three pairs.

The remaining uses of the hull in the bound are accounted for as follows.

* On the three ambiguous diagonals the pressure multiplying the sum of the signed angles vanishes identically. On every other edge affected by a replacement, both opposite triangles satisfy $a^2\le b^2+h^2$ by interval endpoints, so their signed angles are nonnegative. Elsewhere the ordinary [hull argument](../../graphs/README.md#turning-angular-identities-into-a-lower-bound) applies.
* On a pair outside $T$, use the minimum of the [graph-distance lower bounds](../../joint/README.md) over the possible actual triangulations, using .580 if the pair can be an edge. Increase the three bounds from the normal coordinates when applicable.
* All 69 measured intervals lie inside the range used by the face proof after intersecting with .580 and 1.175. The upper endpoint for any measured pair that might be absent from the hull is already below 1.175.

This permits a single certificate for the union. No assumption of Delaunay optimality for the three chosen diagonals is needed.

## Directed numerical checks

Let $s_j$ denote the squared projection error of [the projection comparison](../../lens/UNION.md) to native reference $j=0,1$, and $\tau_j$ its proved cutoff. The quantity bounded below by the tabulated numerator divided by $2^{42}$ is
$$
 E-\sum_j\beta_j(s_j-\tau_j).
$$
A different minimizing orbit would have $s_j>\tau_j$ and $E<U$, a contradiction. [verify_box.py](verify_box.py) outwardly rounds the measured intervals to multiples of .005. It encloses the linear coefficients and the constant of $\sum_j\beta_j(s_j-\tau_j)$ using Arb. These terms enter the pair functions and the subtracted constant, respectively.

Each compressed JSON file has the 9,826 spline integers in the existing $2^{26}$ format, two nonnegative projection weights, and one row per edge in lexicographic order. The weights and the 21 numbers of each edge row are on scale $2^{42}$. The row stores $a_0,c_0$, the intercept and slope of $R$, the axis $C$, the intercept and slope of $w$, then the eight multipliers. The checker bounds $|C|^2$ from above and checks every price sign.

[proof.cpp](proof.cpp) uses the [integer enclosures](../../cells/README.md) and [spline rates](../../consistency/proof.h). At a face midpoint it adds the extra terms and encloses their derivatives on the entire box. With $u,v,n$ as above it uses $dn=-(u\,du+v\,dv)/n$, $dB_\sigma=(Y_\sigma-R)\cdot(dY_\sigma-dR)/B_\sigma$ and $d(z_+^2)=2z_+\,dz$. A box with an unresolved denominator is split. Arithmetic or depth failure aborts verification. The one-variable terms are treated by the same midpoint and derivative method. The tolerance is in millionths and the bound includes every tolerance loss.

The checker also gives an **upper bound on the score of each fixed witness** after removing selected terms. For this it takes lower bounds on the separate maxima at feasible sample points, using only face midpoints with certified circumradius. The following entries are rounded up and are relative to $U$.

| Removed terms | Arbitrary labels | Map 60 |
|---|---:|---:|
| Only the six one-sided squares per edge | −1.05122 | −1.18130 |
| All eight prices per edge | −1.55502 | −1.74150 |

These figures show that both witnesses need the squared terms. Refitting the other coefficients recovers most of this loss.

## Discovery experiments

These are floating-point scores only. Each row compares equal fitting budgets from the same start, with mode 0 using the original splines and mode 1 adding the eight terms. The solver is adapted from the portable optimizer at commit `03501cc`. It locates maxima approximately and can miss them. Differences vary with the hardware and optimizer budget.

| Box | Original | With opposite diagonals |
|---|---:|---:|
| Map 60, width .050 | −.002460 | +.000408 |
| Arbitrary labels, width .045 | −.002116 | +.000103 |
| Arbitrary labels, width .046 | −.003617 | −.001299 |
| Arbitrary labels, width .048 | −.005243 | −.002711 |
| Map 60, whole domain, larger cutoffs | −.054784 | −.052777 |
| Map 60, open row 101100010, larger cutoffs | −.021729 | −.019252 |
| Map 60, open row 11100100001, larger cutoffs | −.020110 | −.018133 |
| Map 60, width .10 rounded to nearest .01, larger cutoffs | −.022378 | −.017948 |

The first four fits use 145 rounds of 270 steps, the last four 35 rounds of 180 steps. The latter use the experimental cutoffs from [wide](../../wide/README.md). No tree-size extrapolation follows from these examples. An additional fit with `GEOMETRY_BEST=1` kept the best rescored iterate for the .045 certificate.

~~~sh
python -B bridge/geometry/trial.py WORK w50 --modes 1 0 --rounds 145 --steps 270
python -B bridge/geometry/trial.py WORK w48 w46 w45 --virtual --modes 1 0 --rounds 145 --steps 270
GEOMETRY_BEST=1 python -B bridge/geometry/trial.py WORK w45 --virtual --reuse --modes 1 --rounds 145 --steps 270
python -B bridge/geometry/trial.py WORK 101100010 11100100001 0.1 all --wide --modes 0 1
python -B bridge/geometry/pack.py WORK/60_proved 50 4
python -B bridge/geometry/pack.py WORK/60_proved_virtual 45 5 --virtual
~~~

Modes 2 and 3 additionally test a separate idea using the spherical triangle inequalities on all triples. If $z_1+z_2+z_3\ge0$ is a centered signed angular inequality, then $(-z_1)_+\le (z_2)_++(z_3)_+$ and $(-z_1)_+^2\le (1+1/r)(z_2)_+^2+(1+r)(z_3)_+^2$ for any $r>0$. These prices did not improve the above fits consistently. The checker has no dependence on these extra search modes.
