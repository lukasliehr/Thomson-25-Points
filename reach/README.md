# Extending the 430 stopping tests

The checks below enlarge the part of the continuous problem that can
stop without further subdivision. They **do not eliminate graph 430**
or prove global optimality.

## Statements

Use the 69 unordered edges of [catalog graph 430](../graphs/fullerenes.txt),
sorted lexicographically with zero-based labels, as coordinates. Write
$y(X)=(x_i\cdot x_j)_{ij\in E_{430}}$ and use ordinary Euclidean
distance in this coordinate space.

* Let $p,q$ be the dot vectors of the candidate and the nearby saddle
  reference 9050, using the [previously fixed matchings](../tube/README.md).
* Let $r$ be the dot vector of the rational 429 reference after the
  permutation `fgoneabhpwvumdcirqxytlkjs` sending 429 labels to 430
  labels. This matches 68 of the 69 edges. All coordinates of $r$,
  **including the remaining pair**, are measured on $E_{430}$.

Assume $X$ is stationary, separated by at least $0.58$, and has energy
at most that of the rational feasible candidate. Every global minimizer
has these properties by the [earlier reductions](../RESULTS.md). Under
any labeling, any one of the following conditions implies that $X$ is
the certified candidate orbit, up to orthogonal transformations and
permutation.

1. $y(X)$ has distance at most **0.081 from the closed segment** $[p,q]$.
   This increases the earlier radius of 0.0357.
2. $y(X)$ has distance at most **0.053 from the entire closed triangle**
   $\operatorname{conv}\{p,q,r\}$, including the neighborhoods past
   its sides and vertices.
3. **For graph 430 itself**, if the labeling is an actual oriented hull
   triangulation (either overall sense), it suffices to be within
   **0.042 of the infinite line** through $p,q$. No restriction on the
   position along the line is needed. This last result uses the weak
   Delaunay sign, so it allows flat diagonals.

The first two results also apply under changes of triangulation.
They concern the distance to the indicated Euclidean sets, without
assuming that interpolated dot vectors are realizable on the sphere.
In addition, the entire radius-0.08 ball about $r$ on these same 430
coordinates is excluded, even when the comparison tuple has a different
hull.

The [extended endpoint check](EXTENSION.md) raises the infinite-line radius in item 3 to **.054** using the later inertia bound. The original .042 proof below is independent of that additional stage. Pass `extended=True` together with `graph430=True` to the interval predicate only after the extended proof.

## Replay

After [the tube calculation](../tube/README.md), run

```sh
python -B reach/replay.py
```

The scripts use the existing NumPy and python-flint environment.
The replay runs [slabs.py](slabs.py), [plane.py](plane.py),
[switch.py](switch.py), [cover.py](cover.py) and [angular.py](angular.py)
in sequence. The first three verify nine matrices of order 1,275.
NumPy provides proposals only. Positive matrix and norm tests use
the existing [interval residual checks](../contraction/kernel.py).
All decimal constants in inequalities below are exact rationals.

For a branch search [box.py](box.py) exposes
`accepts(dots, graph430=False)`, where `dots` maps each sorted edge
pair to an Arb interval. Use `graph430=True` only if the actual
triangulation is known in these labels. A positive result is a
sufficient terminal test under the hypotheses above. A negative result
is inconclusive. The two convex combinations in this helper are
dyadic proposals checked by interval upper bounds on distance.
Running `python -B reach/box.py` exercises the predicates.

## 1. Why constrained references help

Most intermediate points are not equilibria. Instead of assuming a
small absolute gradient, we check that it is almost a linear combination
of the derivatives of one or two selected dot coordinates. Retaining
these linear terms and the corresponding quadratic terms allows a
proof over a projected cell even with a very small energy margin.

Write $L=\|q-p\|$, $s=(q-p)/L$, $u=s\cdot(r-p)$,
$v=\|r-p-us\|$, $t=(r-p-us)/v$. The checker obtains approximately

$$L=0.186790580,\quad u=-0.042406511,\quad v=0.255374261.$$

Use either the single axis $s$ or both axes $s,t$ as the rows of an
orthonormal projection matrix $A$. For a rational reference tuple $P$
write $c=y(P)$ and $a=A(c-p)$. The optional [discovery script](discovery.py) solves
constrained equilibrium at prescribed projected coordinates. Only
the rational data and the interval checks are used in the proof.

In [4.txt](4.txt) and [6.txt](6.txt) the first line is an integer
representing a scalar weight divided by $10^{14}$. In the six files
`two0.txt` through `two5.txt` it gives two weights and a positive number
$\beta$, with the same divisor. In each file the remaining 25 rows
are stereographic pairs with divisor $10^{14}$, using the
[unit chart convention](../local/README.md#center-and-gauge).
The labels are already the 430 labels.

### Local coordinates and error

Assume $\|y(X)-c\|\le0.1$. After optimal alignment, write
$x_i=p_i\sqrt{1-|z_i|^2}+T_i z_i$ in the chart centered at $P$.
Put $F(z)=E(X(z))$, let $D$ be the derivative of $y(X(z))$ at zero,
and $R$ the gauge matrix. Thus $R^Tz=0$.
Let $J=AD$. The checks in [preflight.py](preflight.py) and
[plane.py](plane.py) verify

$$\|DF(0)-w^TJ\|<10^{-10}.$$

At every intermediate reference we recheck the full
[orientation and area argument](../tube/README.md#1-orientation-and-spherical-area),
including the propagation of orientation signs. The numerical basis
$V$ and diagonal entries $M_i$ pass the tests

$$V^T(D^TD+RR^T)V\succ I,$$
$$V^T\big[0.6(D^2F(0)+RR^T)+\beta J^TJ\big]V
       \succ\operatorname{diag}(M_i),\qquad M_i>0.002.$$

In particular $V$ is invertible. Here $D^2F(0)$ denotes the Hessian.
With $z=Vh$ recheck the first-pass
[cubic contraction](../tube/README.md#3-contraction-in-the-edge-metric).
This proves

$$\|h\|\le\|Dz\|\le K=0.118,\qquad
 \|z\|\le\|X-P\|_F\le d=1.94K.$$

Write $y(X)-c=Dz+Z(z)+B(z)$ with the quadratic $Z$ from that proof
and $\|B\|\le0.31d^3+0.24d^4$. For each row $A_j$ the function
$A_j Z(Vh)$ is a quadratic form in $h$. Its matrix is assembled by
`bound` and its operator norm is checked below $b_j$. In the one-axis
calculation use $b_1=0.34$ and in the two-axis calculation
$(b_1,b_2)=(0.321,0.388)$. Consequently, writing $x=A(y(X)-p)$,

$$|(Jz)_j-(x_j-a_j)|\le e_j=b_jK^2+0.31d^3+0.24d^4.\tag{1}$$

### Energy comparison

At a stationary tuple $F(z)=F(z)-DF(z)z/5$. This identity cancels the
homogeneous fifth degree and gives factors $0.8,0.6,0.4,0.2$ on the
first through fourth degrees. Use the same
[quartic certificate](../tube/README.md#4-energy-test-and-proof-of-the-cone-restriction)
with the rank-one or rank-two term $\beta J^TJ$ in the quadratic form
as above. This term is quadratic in the chart coordinates, so it changes
none of the higher terms or remainder estimates. With $W=V$, the calls
to `quadratic_rows` and `square_test` in the previous proof therefore
establish

$$F(z)-F(0)-0.8DF(0)z+\tfrac12\beta\|Jz\|^2\ge0.$$

For intervals $I_j$ enclosing $x_j-a_j+[-e_j,e_j]$ it follows that

$$E(X)\ge F(0)-0.8\cdot10^{-10}d+
\sum_j\min_{b\in I_j}(0.8 w_j b-\beta b^2/2).\tag{2}$$

Each minimum is attained at an endpoint by concavity. We discard a
cell only if the bound is above $U=243.812760299$.

## 2. Segment

For the references numbered 4 and 6 use $\beta=0.027$ and $0.036$,
respectively. They have projected coordinates within $10^{-7}$ of
$0.4L$ and $0.6L$. Their distances from the corresponding points on
the line are less than 0.01720 and 0.01624, respectively.

Any point within 0.081 of the segment with projection outside the
segment is within 0.081 of an endpoint. Within the first or last
30 percent of its length it is within 0.1 of an endpoint, by
$0.3L<0.0586$ and $0.081^2+0.0586^2<0.010$. Apply [the endpoint
tests](../tube/README.md). For projections in the next 20 percent
from either end, use the corresponding new reference. Its projected
error is bounded by $L/10+10^{-7}$, and the sum of its squared projected
and transverse errors is verified below 0.010. Thus (1) applies.
The symmetric version of (2) gives strict lower bounds above
243.8127620 and 243.8127886 on these two central portions.
This proves the first assertion.

## 3. A third reference on the same pair list

The 429 reference uses a different diagonal from 430. The test in
[switch.py](switch.py) proves a radius-0.08 ball around $r$ measured
on the 430 list, without requiring the comparison tuple to have that
hull. This is a separate calculation from the original 429 ball.

The proof is the [aggregate argument](../tube/README.md) with the
following checked parameter changes.

* In `angular` use the 430 reference triples at the permuted 429
  coordinates. The four derivative profile radii are
  $0.02,0.04,0.06,0.08$ with the original upper bounds. The unresolved
  sign test uses $0.08\cdot8.25\sqrt{2\deg(i)}$. A successful
  `safe_fold` proof on the larger radius 0.1 still applies.
  The stress and alignment bounds hold with the same constants.
* The edge estimates now have $\sqrt{1-c_{ij}^2}<0.90$,
  so the cubic radial error constant becomes $0.32$.
  Running the tensor test on $0.98V$ gives an operator bound
  $1.88/0.98$ for $V$ and cubic constant $0.91/0.98^3<0.97$
  by homogeneity. Start with $d_0=0.48$,
  $k_0=0.08+2.2d_0^2$, and use
  $k\le0.08+0.97 k^2+0.32d^3+0.24d^4$.
  The contraction steps $0.20,0.15,0.13,0.121,0.11,0.105,0.10$
  use $d\le1.99k$ after each step.
* The quadratic correction is $0.187(D^TD+RR^T)$. The same quartic
  square completion at radius $k=0.10$ proves the energy bound
  $243.81370280-0.48\cdot10^{-9}-0.187\cdot0.10^2/2>U$,
  using the [earlier reference checks](../alternatives/README.md).

## 4. A planar cover for the triangle

Use coordinates $x=A(y(X)-p)$ with the two rows $s^T,t^T$.
Write the transverse component as $z_\perp=y(X)-p-A^Tx$.
In this plane the triangle $T$ has vertices $(0,0),(L,0),(u,v)$.
Orthogonality gives

$$\operatorname{dist}(y(X),\operatorname{conv}\{p,q,r\})^2
=\operatorname{dist}(x,T)^2+\|z_\perp\|^2.$$

Thus for the claim of radius $0.053$ we need check only
$[-0.11,0.255]\times[-0.065,0.325]$, since the stated projection
bounds on the vertices leave a margin exceeding $0.053$.

For a planar box and a nonzero normal $n$, form
$h(n)=\max(0,L n_1,u n_1+v n_2)$.
The quantity $(n\cdot x-h(n))/\|n\|$ is a lower bound on
$\operatorname{dist}(x,T)$. The verifier takes the maximum of zero
and the interval lower endpoints for finitely many normals, including
the side normals. For the resulting lower bound $m$, discard the
box if $m^2>0.053^2$. Otherwise use
$B^2=0.053^2-m^2$ as the upper bound on $\|z_\perp\|^2$.

The verifier first tries the two endpoint balls, the radius-0.081
segment and the radius-0.08 ball about the third reference, always
using an upper bound on the planar squared distance plus $B^2$.
For any of the six additional references define $a$ as above and
$h=\|c-p-A^T a\|$. A sufficient test to enter its local calculation is

$$\|x-a\|^2+(B+h)^2<0.010.$$

On passing this test the checker tries (2). The projection ranges
$a$ and the energies are computed from the stored data, without
assuming exact equality to the numerical discovery targets.

| Index | Approximate projection | $\beta$ |
|---|---|---:|
| 0 | $(-0.015,0.100)$ | 0.035 |
| 1 | $(0.046,0.098)$ | 0.034 |
| 2 | $(0.110,0.085)$ | 0.033 |
| 3 | $(-0.012,0.154)$ | 0.052 |
| 4 | $(0.064,0.151)$ | 0.072 |
| 5 | $(0.010,0.205)$ | 0.090 |

When none of the tests closes the box, bisect the next coordinate
in cyclic order, including the midpoint in both children. The checker
requires every child to close. The run has **214 leaves**, including
27 outside the region, 67 closed by the preceding four geometric
tests and 120 by the six two-axis estimates. This proves the second
assertion.

## 5. Extrapolation beyond the two endpoints on graph 430

This additional argument uses actual corner-angle closure and the
weak Delaunay sign on specific edges. Assume the graph has the 430
labeling. Define $a=s\cdot(y(X)-p)$ and suppose the distance to the
infinite line is at most $\rho=0.042$. We prove

$$-0.0907<a<L+0.0907.\tag{3}$$

Together with the segment test and
$0.0907^2+0.042^2<0.010$, this proves the third assertion.

For the left end let $e=p$, $d=-s$ and use the edge $(22,23)$.
For the right end use $e=q$, $d=s$ and the edge $(3,11)$.
The respective coordinates beyond these endpoints are $b=-a$ or
$b=a-L$. Write $y(X)=e+b d+z$ with $z\perp d$, $\|z\|\le\rho$.

Let $ij$ be the selected edge and $k,l$ the opposite vertices.
Write $w=(w_0,w_1,w_2,w_3,w_4)$ for the five dot products on
$ij,ik,jk,il,jl$. Put

$$A_1=1+w_0-w_1-w_2,\quad A_2=1+w_0-w_3-w_4,\qquad
r(w)=\sqrt{\frac{(1-w_1)(1-w_2)}{(1-w_3)(1-w_4)}}.$$

The ordinary Euclidean angles opposite the edge have cosine sum
nonnegative, equivalently $A_1+r(w)A_2\ge0$. This follows also from
the [signed angle test](../graphs/README.md) because the two signed angles
are the same odd increasing function of the respective Euclidean
cosines, since the divisor $\sqrt{1-r_{ij}^2/4}$ is shared.
For $b\ge0.27$ each numerator is negative. The checker bounds it at
$0.27$ allowing $\sqrt3\rho$ perturbation and checks both slopes
along $d$ are negative.

### Price on a projection interval

Take a closed interval of $b$ with midpoint $m$ and half-width $h$.
At its center $V=e+md$, the actual displacement in dot coordinates
is $\Delta=\tau d+z$ with $|\tau|\le h$ and
$\|\Delta\|\le R=\sqrt{h^2+\rho^2}$. Interpret $V_j$ as the corresponding
entry on the five selected pairs. The logarithmic derivative gives

$$|\log r(w)-\log r(V)|\le
 \frac R2\sqrt{\sum_{j=1}^4(1-V_j-R)^{-2}}.$$

Positivity of the denominators is checked. For both endpoints $r_*$ of the
resulting ratio interval we prove $B(y)=A_1+r_*A_2<0$. These two tests
suffice since $B$ is affine in $r_*$. With $n=\nabla B$ one immediate
upper bound is
$B(V)+h|n\cdot d|+\rho\|n-(n\cdot d)d\|$.

For a stronger test let $F_i$ be the sum of spherical corner angles at
vertex $i$ minus $2\pi$. At any realization under consideration $F_i=0$.
Choose arbitrary real multipliers $\mu_i$ and put $\Psi=B+\mu^TF$.
[angular.py](angular.py) generates multipliers separately for each ratio
endpoint using a regularized linear solve. Their correctness as an optimum
is irrelevant. The following interval test checks the resulting function.

On a triangle with opposite edge products $(x,y,z)$ and vertex prices
$(a,b,c)$ in matching order set
$G=1-x^2-y^2-z^2+2xyz$, $G_x^*=yz-x$ and similarly for the other
derivatives. Put $v=(b(z-xy)+c(y-xz))/(1-x^2)$. The weighted angle
sum $f$ satisfies, by differentiating its three cosines,

$$\begin{aligned}
 f_x&=(v-a)/\sqrt G,\\
 f_{xx}&=\left((2xv-by-cz)/(1-x^2)-(v-a)G_x^*/G\right)/\sqrt G,\\
 f_{xy}&=\left((c-xb)/(1-x^2)-(v-a)G_y^*/G\right)/\sqrt G .
\end{aligned}$$

All entries in the boxes are checked to have modulus below 1 and
$G>0$ whenever the angular test is used. Bound the Taylor remainder
by enclosing the triangle on the four boxes about $V$ of respective
coordinate radii $R/4,R/2,3R/4,R$. On each, the diagonal plus the sum
of absolute off-diagonal entries in a row gives a diagonal quadratic
upper bound, by $2|uv|\le u^2+v^2$. Combine rows into the common
69 edge slots, weighting these boxes by $(7,5,3,1)/16$ for integration
against $2(1-t)$ in the Taylor formula. Write $H$ for the resulting
diagonal upper matrix. Then

$$\Psi(y(X))\le\Psi(V)+g\cdot\Delta+\Delta^T H\Delta/2,
\qquad g=\nabla\Psi(V).$$

Set $p'=g-(g\cdot d)d$. For any $\gamma>\max(0,\max_i H_{ii})$
complete the square in each coordinate of $z$. The verified upper
bound is

$$\Psi(V)+h|g\cdot d|+h\rho\|H d\|
+\tfrac12 h^2\max(0,\max_i H_{ii})
+\tfrac12\left(\gamma\rho^2+\sum_i\frac{(p'_i)^2}{\gamma-H_{ii}}\right).$$

Only a strictly negative upper bound closes a ratio endpoint. The
checker covers $[0.0907,0.27]$ on each end by recursive closed
bisection, visiting 7 and 13 nodes respectively. Combined with the
unbounded tails this proves (3). No extrapolation argument here is
applied to a different triangulation.
