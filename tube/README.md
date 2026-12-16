# Aggregate stopping regions for Thomson 25

## Theorem

Let $X$ be 25 unit vectors with separation at least $0.58$, stationary
for the sum $E$ of reciprocal chords. Assume $E(X)\le E(P_0)$,
where $P_0$ is the [rational feasible candidate](../local/README.md).
All three hypotheses hold for a global minimizer by the
[separation proof](../marked/README.md). For each row below, $P$ is
a rational reference and $\mathcal E$ a list of 69 unordered pairs.
In any labeling define

$$\Gamma_P(X)=\sum_{ij\in\mathcal E}
\bigl(x_i\cdot x_j-p_i\cdot p_j\bigr)^2.$$

**If one labeling has $\Gamma_P(X)\le 0.010$, the conclusion in the
corresponding row holds.** No assumption on the actual hull, orientation
or symmetry of $X$ is needed.

| Label | Reference $P$ | Pair list | Conclusion |
|---|---|---|---|
| 0 | Candidate | 430 | Congruent to the verified local minimum up to permutation |
| 1 | Saddle 9050 | 430 | Impossible |
| 429 | Saddle 429 | 429 | Impossible |
| 6066 | Saddle 6066 | 6066 | Impossible |

The pair lists are the edges of the indicated rows in the
[degree-5/6 catalog](../graphs/fullerenes.txt), with labels starting
at zero. For 0 and 1 we use the first permutation for each reference
in the [matching check](../alternatives/branch.py), recorded in
[the common kernel](../contraction/kernel.py). The other two references
use the original labels of the [stored coordinates](../alternatives/README.md).
All four labelings are implemented in [centers.py](centers.py).

On 430 write $p,q\in\mathbb R^{69}$ for the two reference dot vectors.
Their squared distance lies in $(0.0348907,0.0348908)$. The entire
closed Euclidean tube of radius **0.0357** about the line segment
$[p,q]$ is covered. For an interior closest point on the segment,
Pythagoras bounds the squared distance to the nearer endpoint by
$0.0357^2+\|p-q\|^2/4<0.010$. If the closest point is an endpoint, the
claim follows directly. Thus a global minimizer in the tube must belong
to the candidate orbit. This statement concerns the segment in the
69 coordinates and does not assume each dot vector is realizable.

This is a local stopping theorem. It leaves continuous regions outside
the four reference balls unresolved.

## Verification

Run the earlier [local](../local/README.md) and
[alternative reference](../alternatives/README.md) checks, followed by

```sh
python -B tube/moments.py
python -B tube/geometry.py
python -B tube/verify.py
python -B tube/box.py
```

The two middle commands take an optional single label from the table.
The implementation imports the interval machinery from
[contraction](../contraction/README.md) and works with the same NumPy and
python-flint dependencies. All decimal thresholds are exact rationals.
NumPy provides untrusted changes of basis and matrix factors. Every
positive matrix test checks strict diagonal dominance with positive
diagonal of $A-LL^T$ by Arb ball arithmetic, using a proposed numerical
factor $L$. Six matrices have order 1,275. These are regenerated during
the checks.

## 1. Orientation and spherical area

By [the moment bounds](MOMENTS.md), under the theorem's hypotheses

$$\|\mathbf1^TX\|<0.03,\qquad
\|X^TX-(25/3)I\|_F<5/6.$$

Here $X$ and $P$ have 25 rows and three columns. Fix the labeling
in the hypothesis. Put $c_{ij}=p_i\cdot p_j$ and
$\delta_{ij}=x_i\cdot x_j-c_{ij}$. Thus $\|\delta\|_2\le0.1$ on
the 69 pairs. The triangles below are **reference triples** with all
three pairs in $\mathcal E$. The checker verifies there are 46 and
each edge is in exactly two.

### Derivative bounds

For the three inner products $u,v,w$ of a triple, put
$g=1-u^2-v^2-w^2+2uvw$. Its positive spherical area is

$$A(u,v,w)=2\arctan\frac{\sqrt g}{1+u+v+w}.$$

We are in the branch $g>0$ with positive dot products. The central
checks $|c_{ij}|<0.78$ and $1-c_{ij}^2<0.87^2$, together with the
positive central products checked from the reference data, keep the
dots between 0 and 1 throughout these intervals. Differentiating gives

$$A_u=\frac{v+w-1-u}{(1+u)\sqrt g}.$$

For the angle at the vertex incident to the two edges with dot
products $u,v$, differentiation of
$\cos\phi=(w-uv)/\sqrt{(1-u^2)(1-v^2)}$ gives

$$\nabla\phi=\frac1{\sqrt g}
 \left(\frac{v-uw}{1-u^2},\frac{u-vw}{1-v^2},-1\right).$$

For each reference triangle, `profile` in [geometry.py](geometry.py)
checks the following inequalities over closed three-dimensional
Euclidean balls in the dot products about that triangle.

| Radius | Upper eigenvalue bound on $-D^2 A$ | Upper norm bound on each $\nabla\phi$ |
|---:|---:|---:|
| 0.025 | 10 | 5.4 |
| 0.050 | 13 | 6.5 |
| 0.075 | 21 | 8.5 |
| 0.100 | 50 | 12.6 |

Each subdivision uses both closed halves. Outside boxes are dropped
by the exact minimum squared distance of the box to the origin in
rescaled variables. A midpoint mean-value enclosure using
$\partial_u g=2(vw-u)$ proves $g>0$. The row check for the symmetric
matrix $-D^2 A$ uses its diagonal plus the sum of absolute off-diagonal
entries. With $h=(v+w-1-u)/(1+u)$ this row before division by $\sqrt g$
has diagonal $(v+w)/(1+u)^2+h(vw-u)/g$ and the off-diagonal
entry for $v$ is $-1/(1+u)+h(uw-v)/g$.

Integrating along the segment from the central triangle, a corner angle
changes by at most $8.25\|\delta_f\|$, where $\delta_f$ is the vector
of its three errors. This is the average of the four gradient bounds.
For the second-order area remainder the weights of the four quarters
against $2(1-t)$ are $(7,5,3,1)/16$. Their weighted average of the
listed Hessian bounds is below 16. Thus

$$A(c_f+\delta_f)\ge A(c_f)+DA(c_f)\delta_f-8\|\delta_f\|^2.\tag{1}$$

### Ruling out folds

For each reference edge $ij$ denote the opposite vertices by $k,l$.
They are on opposite sides of the plane through the origin and
$p_i,p_j$, verified by the determinant signs. To propagate that relation
to $X$, write the five inner products on
$(ij,ik,jk,il,jl)$ as $(u,v,w,x,y)$. Change variables to
$(u,h,k',a,b)$ with

$$2(h,k',a,b)=(v+w-x-y,\ v-w-x+y,\ v+w+x+y,\ v-w+x-y).$$

This transformation is orthogonal, so the five errors still have
joint norm at most $0.1$. In the orthogonal frame on the normalized
sum, difference and cross product of $x_i,x_j$, the differences of
the first two coordinates of $x_k,x_l$ are
$(\sqrt t\,h,\sqrt q\,k')$ with $t=2/(1+u), q=2/(1-u)$.
Their sums are $(\sqrt t\,a,\sqrt q\,b)$. Put

$$D=t h^2+q(k')^2,\quad S=t a^2+q b^2,\quad Z=t ha+q k'b.$$

If the third coordinates have equal signs, their squared difference
$z$ is the smaller root of
$z(4-S-D-z)=Z^2$. Indeed the other root is the square of their sum.
With $\alpha=0.58^2$, if
$D<\alpha$ and $(\alpha-D)(4-S-\alpha)>Z^2$, then
$\alpha-D$ lies strictly between the roots and $D+z<\alpha$.
That would violate separation. The routine `safe_fold` tests these two
inequalities by subdividing the five-dimensional ball, dropping only
boxes entirely outside it. A failure, including a subdivision cap, leaves
the two triangles unjoined. A success forces their orientation signs
relative to $P$ to agree.

The resulting group sizes are $(44,1,1)$ for each 430 reference,
$(46)$ for 429 and $(40,1,1,1,1,1,1)$ for 6066.
Use a global reflection if needed so that the largest group agrees with
the center. The checker verifies that the triangles at every vertex are
one cycle in the positive orientation of $P$. The sum of the signed
turns in this cycle at $X$ is a multiple of $2\pi$. For any prescribed
signs the sum differs from the correspondingly signed sum of the
central angles by at most

$$8.25\sum_{f\ni i}\|\delta_f\|
\le 8.25\sqrt{2\deg(i)}\cdot0.1,$$

by Cauchy–Schwarz and the edge multiplicities. At a vertex with one
unresolved triangle, `orientation` tests the sign choice where that
one triangle is reversed. If the resulting central sum is separated
from both endpoints of $(0,2\pi)$ by more than this error, reversal
is impossible. Iterating resolves all triangles.

At $P$ every angle sum is within $0.001$ of $2\pi$ and is a multiple
of $2\pi$, hence equals it. Since the maximum degree is six, the last
bound forces every sum at $X$ to equal $2\pi$ as well. By spherical
excess, the 46 areas sum to $25\cdot 2\pi-46\pi=4\pi$ at both tuples.
The same is true near $P$ by continuity of the orientations.

## 2. A stress matrix from area

For each edge let $s_{ij}$ be half the sum of its two area derivatives
at the reference. Form a symmetric matrix $S$ with off-diagonal
entries $s_{ij}$, zero on nonedges, and
$S_{ii}=-\sum_{j\ne i}s_{ij}c_{ij}$.
The total area is constant near $P$, so its tangent derivative
$2\sum_j s_{ij}(p_j-c_{ij}p_i)$ vanishes at each vertex.
Thus $SP=0$. By (1) and the equal total areas,

$$\operatorname{tr}(X^TSX)=2\sum_{i<j}s_{ij}\delta_{ij}
\le 16\|\delta\|^2\le0.16.$$

Put $B=P^TP$, $L=I-PB^{-1}P^T$, $m=L\mathbf1$. The numerical checks give

$$S+I-1.88L+0.1mm^T\succ0,\qquad B\succ8.3I,\qquad
\|B-(25/3)I\|_F<0.04,\qquad\|\mathbf1^TP\|<0.002.$$

Write $X=PA+Z$ with $A=B^{-1}P^TX$, $Z=LX$.
The moment bounds give $7.5I\prec X^T X\prec9.17I$, hence
$\|A\|_{op}<1.06$ and $\|\mathbf1^TZ\|<0.033$.
Applying the positive matrix inequality to $Z$ gives

$$z^2=\|Z\|_F^2\le (0.16+0.1\cdot0.033^2)/0.88.$$

For $C=A^TBA=X^TX-Z^TZ$ take a polar decomposition
$B^{1/2}A=Q C^{1/2}$. Then
$\|P(A-Q)\|_F=\|C^{1/2}-(Q^TBQ)^{1/2}\|_F$.
For positive matrices, a difference of square roots in Frobenius norm is
bounded by the norm of the difference divided by the sum of the two
smallest square-root eigenvalues. This follows by diagonalizing the
left and right matrices separately in
$C-D=C^{1/2}(C^{1/2}-D^{1/2})+(C^{1/2}-D^{1/2})D^{1/2}$.
Thus optimal alignment over orthogonal transformations with this
labeling fixed gives

$$d^2=\min_{Q'\in O(3)}\|X-PQ'\|_F^2
\le z^2+\frac{(5/6+0.04+z^2)^2}{(\sqrt{7.5-z^2}+\sqrt{8.3})^2}<0.48^2.$$

## 3. Contraction in the edge metric

Use the [local chart and gauge](../local/README.md#center-and-gauge)
$x_i=p_i\sqrt{1-|t_i|^2}+T_i t_i$, $R^Tt=0$ after optimal alignment.
Let $F(t)=E(X(t))$. Here $D$ denotes the 69-by-50 derivative matrix
of the **dot products** at zero. Write $u=Dt$ and $\kappa=\|u\|$.
With $a_i=|x_i-p_i|^2$ we have

$$x_i-p_i=T_i t_i-a_i p_i/2,\qquad
|t_i|^2=a_i-a_i^2/4,\qquad \|t\|\ge d\sqrt{1-d^2/4}.$$

Let $c=p_i\cdot p_j$, $\ell_i=p_j\cdot T_i t_i$,
$\ell_j=p_i\cdot T_j t_j$. Direct expansion gives

$$\begin{aligned}
\delta_{ij}&=u_{ij}+Z_{ij}(t)+B_{ij},\qquad u_{ij}=\ell_i+\ell_j,\\
Z_{ij}(t)&=(T_i t_i)\cdot(T_j t_j)-c(|t_i|^2+|t_j|^2)/2,\\
B_{ij}&=-(\ell_i a_j+\ell_j a_i)/2-c(a_i-a_j)^2/8 .
\end{aligned}$$

For these four centers the checker verifies $0<c<0.78$ and
$\sqrt{1-c^2}<0.87$ on every edge. Thus $|\ell_i|\le0.87\sqrt{a_i}$.
Using the same sum estimates as in
[the chord contraction](../contraction/README.md#2-a-quadratic-contraction-of-the-edge-errors)
gives $\|B\|\le0.31d^3+0.24d^4$.
In detail, $\sum_{ij}(\sqrt{a_i}a_j+\sqrt{a_j}a_i)^2\le
2\sum_i a_i^2(d^2-a_i)\le d^6/2$ and
$\sum_{ij}(a_i-a_j)^4\le6d^8$.
The cruder bound
$|\delta_{ij}-u_{ij}|\le0.89(a_i+a_j)$ follows by expanding the
dot product in $x_i-p_i$ directly. Therefore
$\kappa\le0.1+2.2d^2$ by maximum degree six.

### Normalized directions

Set $H=D^2F(0)+RR^T$ and $G=D^TD+RR^T$.
The numerical basis $V$ and numbers $L_i$, $0\le i<50$, satisfy

$$V^TGV\succ I,\qquad V^THV\succ\operatorname{diag}(L_i).$$

These are verified inequalities, with no assumption that the computed
columns are exact eigenvectors. Consequently $V$ is invertible, and
$t=Vz$ gives $\|z\|\le\kappa$ on the horizontal slice.

All four references use a first pass with $W=V$. For 0 and 1 we will
also prove a restriction to the cone

$$\sum_{i\ge1} L_i z_i^2\le z_0^2/4.\tag{2}$$

Here $L_i>0$ for $i\ge1$, as checked. On the cone repeat the calculation
with $W=V\operatorname{diag}(1+0.8a_i)^{-1/2}$, where $a_0=-1/4$ and
$a_i=L_i$ otherwise. We temporarily use $a_i$ for these diagonal
coefficients only. In both passes $t=W y$ for some
$\|y\|\le\|z\|\le\kappa$. This change of coordinates reduces the
allowable perturbations perpendicular to the first mode.

### A cubic contraction bound

Take the inner product of the exact expansion with $u$. The checks in
`metric` in [verify.py](verify.py) bound the operator norm of $W$
and establish $|\langle u,Z(t)\rangle|\le\sigma\kappa^3$.

| Pass | Operator norm bound | Cubic constant $\sigma$ |
|---|---:|---:|
| First | 1.88 | 0.91 |
| On the cone | 1.34 | 0.19 |

For the cubic constant, the checker symmetrizes the cubic tensor
of $\langle DWy,Z(Wy)\rangle$ in its three arguments and bounds the
operator norm of its $50\times2500$ flattening. Contract against
$y$ and $y\otimes y$ to obtain the displayed estimate. Thus for
$\kappa>0$ division of the inner-product identity yields

$$\kappa\le0.1+\sigma\kappa^2+0.31d^3+0.24d^4.\tag{3}$$

For $\kappa=0$ we already have $t=0$. On the first pass start with
$d\le0.48$ and $\kappa\le0.1+2.2\cdot0.48^2$. The thresholds
$0.20,0.15,0.13,0.121,0.118$ are applied in that order. At each step
the right side of (3) minus the left is strictly negative at the new
threshold and at the old upper bound on $\kappa$, with the current
upper bound on $d$. Convexity excludes this interval. After the step,
update $d\le1.94\kappa$ by the chart and operator bounds.
The second pass starts with $\kappa\le0.118$ and
$d\le1.94\cdot0.118$, which together with $\|W\|<1.34$ give
$d\le1.37\kappa$. Apply the same rule with thresholds $0.106,0.104$,
using this smaller distance factor. The routine `contract` checks all
these scalar comparisons.

## 4. Energy test and proof of the cone restriction

Let $K$ be $0.118$ or $0.104$ according to the pass.
The reference energy lower bounds and credits $b$ are as follows.

| Label | Lower bound for $F(0)$ when needed | $b$ |
|---|---:|---:|
| 0 | — | 0 |
| 1 | 243.81286697 | 0.000211 |
| 429 | 243.81370280 | 0.00187 |
| 6066 | 243.81537101 | 0.00517 |

Define $\xi=b/K^2$. Only the first pass on 0 and 1 uses the additional
coefficient $\rho=0.085$. All other tests take $\rho=0$.
Put

$$P(z)=z_0^2/4-\sum_{i\ge1} L_i z_i^2,\qquad
M_i=0.6L_i+\xi+\rho
\begin{cases}1/4&i=0,\\-L_i&i>0.\end{cases}$$

At a stationary tuple $DF(t)=0$, so $\widehat F(t)=F(t)-DF(t)t/5$
has the same value as $F(t)$. For the Taylor parts at zero,
$\widehat F_j=(1-j/5)F_j$. In particular the degree-five part vanishes.
The matrix test proves

$$F(t)-F(0)-0.8 DF(0)t+\xi\kappa^2/2+\rho P(z)/2
\ \ge\ 5\cdot10^{-9}\|t\|^2.\tag{4}$$

To see the implications first, at centers 1, 429 and 6066 the earlier
reference checks give $\|DF(0)\|<10^{-9}$. The indicated lower bound
for $F(0)$ minus $0.48\cdot10^{-9}+b/2$ exceeds $U$ in each case.
Thus (4) with $\rho=0$ excludes these references, and with $\rho>0$
forces $P(z)>0$. At center 0, $\|DF(0)\|<10^{-57}$.
For $\|t\|<10^{-6}$ local uniqueness already concludes the proof.
For larger norms the right side dominates the gradient error strictly.
Since $E(X)\le E(P_0)$, the first pass forces $P(z)>0$,
i.e. (2). The second pass is then contradictory, as required.

### The interval matrix proof of (4)

Use the verified stationary expansion from
[the earlier quartic proof](../contraction/README.md#4-stationarity-removes-the-fifth-degree).
The quadratic part of the left side in (4) is at least
$\frac12\sum_i M_i z_i^2$ by the basis tests, $\xi\ge0$, and
$\kappa\ge\|z\|$.
For the higher orders the checker uses `quadratic_rows` from
[contraction/lift.py](../contraction/lift.py). It builds the cubic
$0.4 F_3(Vz)$ and the quartic $Q(z)$ equal to $0.2F_4(Vz)$ minus
the certified bound for all degrees at least six. In this application,
for every pair $i,j$, including nonedges, the norms controlling the
tail are bounded using $t=W y$, $\|y\|\le K$. In detail, write
$U_i y=T_i (Wy)_i$. The two scalar bounds used at radius $K$ are
$K\|U_i-U_j\|/r_{ij}$ and $K\|[U_i^T,U_j^T]^T\|/\sqrt{r_{ij}}$
with $r_{ij}=|p_i-p_j|$. The call scales $W$ by $K/0.14$ because the
reused routine internally multiplies these operator norms by $0.14$.
All Taylor terms through order four are still computed at $Vz$.

The verifier checks $M_i>0.002$. Write $0.4 F_3(Vz)=\sum C_{ijk} z_i z_j z_k$
with the last two indices symmetric. Just as in the
[earlier square completion](../contraction/README.md#completing-the-squares)
put

$$A_i(z)=\sum_{jk}\frac{M_i(C_{ijk}+C_{jik}+C_{kij})}
 {M_i+M_j+M_k}z_j z_k.$$

Then $\sum_i z_i A_i(z)=0.4F_3(Vz)$.
Choose $\mu_i/M_i=0.04$ on the first two modes and
$0.37$ (first pass) or $0.455$ (second pass) on the other 48.
Write $\gamma_i=0.49999M_i-\mu_i$.
The matrix test in `square_test` proves nonnegativity of

$$Q(z)-\sum_i A_i(z)^2/(4\mu_i)+
     \frac{\|z\|^2}{K^2}\sum_i\gamma_i z_i^2.\tag{5}$$

The Gram basis is $b_{ij}=(2-\delta_{ij})z_i z_j$, $i\le j$.
First collect the products of quadratics and the negative squares.
Symmetrize by the same three-pairing rule as in
[the original Gram construction](../contraction/README.md#verifying-the-matrix-for-2).
In particular, with two occurrences of indices from $\{0,1\}$,
the pairing joining them receives zero, the other two receive half
the sum each. The final term of (5) is diagonal, with entries
$\gamma_i/K^2$ for $i=j$ and $(\gamma_i+\gamma_j)/(4K^2)$ otherwise.
The resulting matrix passes the interval positive residual check.

Now $\mu_i z_i^2+z_i A_i(z)\ge-A_i(z)^2/(4\mu_i)$ and
$\|z\|\le K$. Substitution of (5) leaves the margin
$0.00001\sum_i M_i z_i^2\ge5\cdot10^{-9}\|t\|^2$ since
$\|V\|<1.88$. This proves (4).

## 5. Using the test across changes of triangulation

[box.py](box.py) exposes `upper(dots,label,perm)` for a dictionary of
rigorous Arb dot-product intervals. The permutation maps reference
labels to current labels. The returned upper bound is the sum of
squared upper absolute errors. `accepts` compares this with $0.010$.

For a 430 cell that may straddle the perpendicular bisector, the test
`segment_accepts` uses $v=y-(p+q)/2$ for the current 69-dot vector $y$.
The identity

$$\min(\|y-p\|^2,\|y-q\|^2)=
\|v\|^2+\|p-q\|^2/4-|v\cdot(q-p)|$$

allows different realizations in a common box to use different endpoint
proofs. The checker verifies a midpoint box of radius $0.004$ in
**each** dot coordinate. This is a covering assertion. No realization
of the midpoint itself is needed.

For the next two tests, assume $X$ is in the indicated current spherical
triangulation, as is automatic within that graph's domain in the global
search. Its 69 chord intervals are given. When a reference pair $kl$ is
missing, use a shared edge $ij$ with opposite vertices $k,l$. Let

$$u=t_{ij},\quad v=t_{ik},\quad b=t_{jk},\quad w=t_{il},
\quad d=t_{jl},\quad t_{ij}=x_i\cdot x_j.$$

With $g=1-u^2$, $a=b-uv$, $e=d-uw$, the exact identity is

$$t_{kl}=vw+\frac{ae-\sqrt{[g(1-v^2)-a^2][g(1-w^2)-e^2]}}g.$$

This follows by resolving both third vertices in the frame on $x_i$,
the positive tangent toward $x_j$, and their cross product. The two
third components have opposite signs by the orientation of the current
triangulation. Flat diagonals are allowed. The checker encloses this
formula directly. It tests the positiveness of the denominator and
both radicands before using it.

Two nonempty current-graph boxes pass, using the explicit permutations
in `MATCH`. They are centered at the ordinary chord lengths of the
tuples in [8400.txt](8400.txt) and [427.txt](427.txt), with the
stereographic integer convention of the local proof and divisor
$10^{10}$. Radii below are uniform in all 69 current chord lengths.
Each witness is verified to have 46 strictly supporting triangles of
the required incidences with the origin on their inner side, so its
hull has exactly that triangulation.

| Current graph | Reference | Diagonals inferred | Chord radius | Upper bound on $\Gamma$ |
|---|---|---:|---:|---:|
| 8400 | 429 | 2 | 0.001 | 0.009889 |
| 427 | 6066 | 3 | 0.0045 | 0.009107 |

Thus neither box contains a global minimizer. These examples do not
exclude arbitrary realizations of the two current graphs.
