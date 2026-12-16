# Larger certified regions on both sides of graph 430

This module gives sufficient stopping tests around both known 430
centers. It does **not** close the whole triangulation. It uses the two
rational centers and the exact local minimum certified earlier. Run the
existing [local](../local/README.md) and
[alternative](../alternatives/README.md) checks, then

```sh
python -B contraction/align.py
python -B contraction/lift.py
python -B contraction/stationary.py
```

The scripts need NumPy and python-flint. No solver or external witness
file is needed. NumPy proposes bases, norms and Cholesky factors. All
inequalities are verified by Arb balls at 96 bits. In particular a positive
matrix test treats the numerical factor $L$ as arbitrary and proves
that the residual $M-LL^T$ has positive diagonal and is strictly row
diagonally dominant. Numerical proposals can cause a failed replay but
are never accepted without an independent check.

## Result and use in a box search

Let $P$ denote either rational reference, in the first of its two
[matchings](../alternatives/branch.py) to the labels of row 430. The exact
permutations from original labels to the new labels are `LABELS` in
[kernel.py](kernel.py). Measure chord errors
$\eta_e=|x_i-x_j|-|p_i-p_j|$ on all 69 edges of this labelled
triangulation, including the added diagonal. The reference distances
are measured at the rational centers.
Assume the comparison tuple has separation at least $0.58$,
which the [global reduction](../marked/README.md) guarantees for a
global minimizer. No specific hull, mirror symmetry or stationarity of
the comparison tuple is required.

**Simple test.** It suffices that $|\eta_e|\le0.010$ on every edge.
For stationary tuples such as a hypothetical global minimum, section 4
instead allows $|\eta_e|\le0.013$ on every edge.

**More flexible test.** The following three conditions together suffice.

1. Every $|\eta_e|\le0.020$.
2. $\sum_{e=1}^{69}\eta_e^2\le0.08307^2$.
3. On the five edges below, in order, both weighted sums
   $\sum_{i=1}^5 w_i\eta_{e_i}^2$ are at most $0.0102^2$. The weights are
   $(84,6,6,2,2)/100$ and $(24,32,32,6,6)/100$.

| Center | $e_1$ | $e_2$ | $e_3$ | $e_4$ | $e_5$ |
|---|---|---|---|---|---|
| 0, candidate | 22,23 | 3,11 | 0,6 | 7,17 | 17,18 |
| 1, saddle 9050 | 3,11 | 22,23 | 7,17 | 13,14 | 0,6 |

The simple test implies all three by $\sqrt{69}<8.307$. Given a box,
substitute upper bounds for the absolute errors, including any rounding
in the reference lengths. In either test the conclusions are as follows.

* For center 0, $E(X)\ge E(X_*)$ with equality only on the certified
  minimum orbit, up to orthogonal transformations and permutations.
* For center 1, $E(X)>243.8127658$, above the incumbent. This holds even
  though the region contains a stationary saddle. With the larger
  stationary test alone the guaranteed lower bound is $243.8127613$.

The optional [box predicate](box.py) exposes these tests to a search.
In the module directory, call `accepts(box, label, stationary=True)`
for a search restricted to stationary tuples. Use `False` for the
keyword when stationarity is unavailable. Keys of `box` are ordered
pairs $i<j$ in row 430 and values are pairs of rigorous lower and upper
chord bounds. Passing decimal strings avoids premature rounding.
A negative return leaves the box unresolved. A positive return uses
the separation assumption above and the conclusion for the specified
center. Running `python -B contraction/box.py` exercises both predicates.

The proof below supplies the analytic steps of both verifiers. It uses
the horizontal gauge from [the local proof](../local/README.md).
All decimal constants in inequalities are exact rationals.

## 1. Coarse alignment from all directed edge frames

For each directed edge $a=(i,j)$ write $F_a(X)$ for the frame with columns

$$x_i,\qquad (x_j-u x_i)/\sqrt{1-u^2},\qquad
(x_i\times x_j)/\sqrt{1-u^2},\qquad u=x_i\cdot x_j.$$

The 46 triangles are the triples spanning three edges. We first verify
that, after one possible global reflection, every triangle has the same
orientation as at $P$. For a triangle $ijk$ put $v=x_i\cdot x_k$,
$w=x_j\cdot x_k$ and $g=1-u^2-v^2-w^2+2uvw$. Then the coordinates of the
third vertex in frame $F_a(X)$ are

$$\left(v,\frac{w-uv}{\sqrt{1-u^2}},
 \frac{\pm\sqrt g}{\sqrt{1-u^2}}\right).$$

On the chord intervals of radius $0.020$, `orientation` encloses $g$ by
its value at the center plus the mean value remainder and checks $g>0$.
For each two adjacent triangles it bounds the possible distance between
the two third vertices if their signs agree. When this upper bound is
less than $0.58$, the signs must disagree, both here and at the reference
(which itself has separation above $0.667$). Connect such triangle pairs.
The checker verifies connectivity, so the orientation ratios relative to
the center agree on all triangles.

### Frame changes and angle errors

Write $Q_a=F_a(X)F_a(P)^T$ and use a weighted graph with 138 nodes, one
per directed edge. A link $s=(a,b)$ of weight 3 joins an edge to its
reversal. At each triangular corner $i$ there is a weight-1 link
from $(i,j)$ to $(i,k)$. Each link satisfies

$$Q_b=Q_a\exp([h_s]_\times\alpha_s),\qquad [h]_\times x=h\times x.$$

For reversal, $h_s$ is the normalized $p_i\times p_j$ and $\alpha_s$
is the change in $2\arcsin(r_{ij}/2)$. This follows by multiplying the
two reversal matrices of [the edge proof](../local/EDGES.md).
For a turn, $h_s=p_i$ and $\alpha_s$ is the change in the signed angle of
magnitude $\arccos((w-uv)/\sqrt{(1-u^2)(1-v^2)})$.
The sign is $\operatorname{sgn}\det(p_i,p_j,p_k)$.

Let $J_s$ be that angle's derivative row in **chords** at $P$, and let $I_s$
be its one or three input edges. To check the turn derivatives define

$$b=\big((v-uw)/(1-u^2),(u-vw)/(1-v^2),-1\big),\quad
a=(vw-u,uw-v,uv-w).$$

The unsigned angle has dot-coordinate gradient $b/\sqrt g$. Thus in
chords its gradient entries are $-r_i b_i/\sqrt g$ and Hessian entries

$$\frac{r_i r_j(\partial_j b_i-b_i a_j/g)-\delta_{ij}b_i}{\sqrt g},$$

where $\partial_j$ denotes dot-coordinate differentiation.
`coefficients` subdivides the three chord intervals into $3^3$ boxes and
bounds this Hessian $H$ on each. With $n=|I_s|$ it computes an upper
bound $h$ on $\max_{v\in\{-1,1\}^n}|Hv|/\sqrt n$. The same formula
with $n=1$ uses the reversal second derivative. The maximum over the
unit cube occurs at a corner by convexity. Consequently, with
$\epsilon=0.020$,

$$|\alpha_s-J_s\eta|\le\epsilon\sqrt n\,h\,\|\eta_{I_s}\|/2,\qquad
|\alpha_s|\le c\epsilon,\qquad c=\|J_s\|_1+\epsilon n h/2.$$

Set $\beta_s=2\tan(\alpha_s/2)$,
$\sigma_s=2\tan(c\epsilon/2)$,
$\tau_s=\epsilon\sqrt n\,h/2+(\sigma_s/(c\epsilon)-1)c$.
Monotonicity of $\tan(x)/x$ for $0<x<\pi/2$ gives
$|\beta_s|\le\sigma_s$ and
$|\beta_s-J_s\eta|\le\tau_s\|\eta_{I_s}\|$.
For link weights $w_s$ the checker verifies

$$\max_e\sum_{s:e\in I_s}w_s\tau_s^2<0.49^2,\qquad
\tfrac12\max_a\sum_{s\ni a} w_s\sigma_s^2<0.105^2.$$

### Recovering the vertex displacements

Write $\bar Q$ for the mean frame rotation and $V_a=Q_a-\bar Q$,
$V^2=\sum_a\|V_a\|_F^2/2$. The exact half-angle formula gives

$$Q_b-Q_a=\tfrac12(Q_a+Q_b)[h_s]_\times\beta_s
=\bar Q [h_s]_\times J_s\eta+E_s.$$

Since $\|\bar Q\|_{op}\le1$, $\|[h_s]_\times\|_F=\sqrt2$ and
$\|[h_s]_\times\|_{op}=1$, the triangle inequality and
$\|(V_a+V_b)/2\|_F^2\le(\|V_a\|_F^2+\|V_b\|_F^2)/2$ yield

$$\left(\tfrac12\sum_s w_s\|E_s\|_F^2\right)^{1/2}
\le 0.49\delta+0.105V=:e,\qquad\delta=\|\eta\|_2.$$

Let $B$ be the oriented incidence matrix, $W=\operatorname{diag}(w_s)$,
$L=B^TWB$ and $C=(L+\mathbf1\mathbf1^T)^{-1}B^TW$. Here $CB$ subtracts the
mean. The checker verifies a spectral gap $>0.124$ for $L$, giving
$\|CW^{-1/2}\|_{op}<2.84$. It also verifies that the map
$\eta\mapsto k=C(h_s J_s\eta)_s$ has norm below 5 (Euclidean norms,
stacking all three components). Applying $C$ to the frame differences
therefore gives $V\le5\delta+2.84 e$.

Let $U$ average the arcs at each initial vertex. Since $Q_a p_i=x_i$
for $a=(i,j)$, the linear part of $x_i-\bar Q p_i$ is
$\bar Q((Uk)_i\times p_i)$. The map
$\eta\mapsto((Uk)_i\times p_i)_i$ has checked norm below $1.40$.
For the remainder, write $Z=UCW^{-1/2}$. The map on each output component
of $((UC E)_i p_i)_i$, acting on the appropriately weighted rows of $E_s$,
has row Gram matrix $[(ZZ^T)_{ij}(p_i\cdot p_j)]$. Its norm as a map
is checked below $1.10$. Thus the total displacement from $\bar Q P$
is at most $1.40\delta+1.10\sqrt2\,e$.

Finally $I-\bar Q^T\bar Q=\sum_a V_a^T V_a/138$. Replacing $\bar Q$ by its
orthogonal polar factor costs at most
$5(1-\sqrt{1-2V^2/138})\le5.1V^2/138$ on the tuple.
Substituting $\delta\le0.08307$ into these scalar inequalities,
`scalars` proves that optimal orthogonal alignment with these labels
fixed gives $d=\|X-P\|_2<0.325$.

## 2. A quadratic contraction of the edge errors

Use the chart $x_i=p_i\sqrt{1-|t_i|^2}+T_i t_i$ and $R$ from
[the local proof](../local/README.md). Optimal alignment gives $R^Tt=0$.
Let $D$ be the derivative of the 69 chords in this chart, so

$$(Dt)_{ij}=-(p_j\cdot T_i t_i+p_i\cdot T_j t_j)/r_{ij},\qquad
r_{ij}=|p_i-p_j|.$$

Set $G=D^TD+RR^T$, $D^+=G^{-1}D^T$, $\Pi=DD^+$.
The interval inverse is checked by the arithmetic of the replay.
Since $DR=0$ by rotation invariance, $D^+Dt=t$ on $\ker R^T$,
and $\Pi$ is an orthogonal projector. The checked bounds are
$\|D\|<2.2$ and $\|D^+\|<1.37$.

Write $a_i=|x_i-p_i|^2$, $c=p_i\cdot p_j$, $r=r_{ij}$ and $\ell_i=p_j\cdot T_i t_i$,
$\ell_j=p_i\cdot T_j t_j$. For $u=Dt$ put $\kappa=\|u\|_2$.
Since $x_i-p_i=T_i t_i-a_i p_i/2$ and $|t_i|^2=a_i-a_i^2/4$, expansion
of the squared chord gives the exact identity

$$u_{ij}=\eta_{ij}+\frac{\eta_{ij}^2}{2r}+Z_{ij}(t)+B_{ij},$$

$$Z_{ij}(t)=\frac{T_i t_i\cdot T_j t_j-c(|t_i|^2+|t_j|^2)/2}{r},
\qquad B_{ij}=-\frac{\ell_i a_j+\ell_j a_i}{2r}
-\frac{c(a_i-a_j)^2}{8r}.$$

Here $|\ell_i|/r\le\sqrt{a_i}$. For the first remainder term,
$\sum_{ij}(\sqrt{a_i}a_j+\sqrt{a_j}a_i)^2
\le 2\sum_i a_i^2(d^2-a_i)\le d^6/2$.
For the second, $\sum_{ij}(a_i-a_j)^4\le 6d^8$ by maximum degree six.
Using $r>0.667$ and $|c|<0.78$ gives
$\|B\|_2\le b(d)=0.36d^3+0.4d^4$.

The checker builds the 69 symmetric matrices $W_e$ representing
$Z_e(D^+u)=u^TW_e u$. Let $M$ have rows given by the flattened matrices
$W_e$. Then $Z(t)=M(u\otimes u)$.
The tests in `edge_quadratic` give $\|\Pi M\|<1.19$ and
$\|W_e\|<0.54$ on the five selected edges.
Projecting the identity by $\Pi$ now gives

$$\kappa\le \delta(1+0.020/1.334)+1.19\kappa^2+b(d).$$

Initially $d<0.325$ and $\kappa\le 2.2\cdot0.325$.
For each successive threshold $0.15,0.105,0.099,0.098,0.097$, the
right side minus $\kappa$ is strictly negative at that threshold and
at the previous upper bound, using the current $d$ bound. Convexity
excludes the interval between them. After each step update
$d\le1.39\kappa$ using
$\|t\|\ge d\sqrt{1-0.325^2/4}$ and $\|D^+\|<1.37$.
These arithmetic checks are in `scalars`.

Finally apply each of the two weighted norms directly to the unprojected
edge identity. The resulting bounds on $u=Dt$ are

$$\kappa\le0.097,\qquad
\|u\|_w\le 0.0102(1+0.020/1.334)+0.54\kappa^2+b(1.39\kappa)<0.0165.$$

## 3. Energy as a quartic lower bound

Let $F(t)=E(X(t))$ and let $F_j$ denote its degree-$j$ homogeneous Taylor
part. We show that on the horizontal slice in the region from step 2,

$$F(t)-F(0)-DF(0)t+\frac{\xi}{2}\|Dt\|^2
\ge 10^{-8}\|t\|^2,\qquad
\xi=\begin{cases}0&\text{candidate},\\0.0215&\text{saddle}.\end{cases}\tag{1}$$

This immediately suffices. For the candidate, $\|DF(0)\|<10^{-57}$, so
if $\|t\|\ge10^{-6}$ we have $F(t)>F(0)$. For smaller chart norm apply
the original local convexity result. For the saddle,
$F(0)>243.81286697$ and $\|DF(0)\|<10^{-9}$ by
[the reference checks](../alternatives/README.md).
Subtracting $0.135\cdot10^{-9}+0.01075\cdot0.097^2$ leaves more than
$243.8127658$.

### Polynomial and tail for one pair

In this part sum over **all** 300 pairs, with $r,c,\ell_i,\ell_j$ as in
step 2. Set $s_i=|t_i|^2$, $m=T_i t_i\cdot T_j t_j$, $n=s_i+s_j$,
$L=\ell_i+\ell_j$, $Z=m-cn/2$, $U=-(s_i\ell_j+s_j\ell_i)/2$,
$W=-c(s_i-s_j)^2/8$. The cubic and quartic contributions are

$$F_{3,ij}=r^{-3}U+3r^{-5}LZ+\tfrac52 r^{-7}L^3,$$

$$F_{4,ij}=r^{-3}W+\tfrac32r^{-5}(Z^2+2LU)
+\tfrac{15}{2}r^{-7}L^2 Z+\tfrac{35}{8}r^{-9}L^4.$$

These follow by expanding $(2-2x_i\cdot x_j)^{-1/2}$ at $c$.
For higher orders the [pair majorant](../local/BASIN.md#pair-majorant-and-fourth-moments)
applies with $x=|T_i t_i-T_j t_j|/r$ and $y=\sqrt{n/r}$.
Specifically $r$ times the absolute Taylor tail is bounded by the terms
of total degree at least five in

$$G_0(x,y)=\frac1{1-x-a},\qquad
a=\frac{1-\sqrt{1-r y^2}}r.$$

For each pair the matrices $B_i u=T_i (D^+u)_i$ give
$x\le X=0.097\|B_i-B_j\|/r$ and
$y\le Y=0.097\|[B_i^T,B_j^T]^T\|/\sqrt r$.
The checker rounds operator norms upward using positive matrix tests
and verifies $X<0.2$, $Y<0.15$, $rY^2<0.03$.
Writing $m_0=(1-X)^{-1}$, the degree-at-least-five tail is bounded by

$$A_1 x^4 + A_2 x^2 y^2 + A_3 y^4,$$

$$\begin{aligned}
A_1&=Xm_0,\\
A_2&=X(4-3X)m_0^2/2,\\
A_3&=rX(2-X)m_0^2/8+0.26Y^2m_0^2+
(m_0^3-1)/4+0.27Y^2 m_0^3+
\frac{0.14Y^2m_0^3}{1-X-0.51Y^2}.
\end{aligned}$$

Indeed $0\le a-y^2/2-r y^4/8\le y^6/(4(1-r y^2))<0.26 y^6$
for $y>0$ by the binomial series and $r\le2$. Thus
$a-y^2/2\le0.26y^4$, $a\le0.51 y^2$,
$a^2-y^4/4\le0.27 y^6$, and $a^3\le0.14 y^6$.
Remove degrees through four from
$G_0=(1-x)^{-1}+a(1-x)^{-2}+a^2(1-x)^{-3}
+a^3(1-x)^{-3}/(1-x-a)$ to obtain the displayed coefficients.
The checker sums
$F_{4,ij}-(A_1 x^4+A_2 x^2 y^2+A_3 y^4)/r$ into a quartic $Q$.

### Completing the squares

Take $H=D^2F(0)+RR^T+\xi G$. With $t=Vz$, `basis` verifies two
matrix inequalities for a square numerical matrix $V$ and 50 positive
numbers $\lambda_i$,

$$V^T H V\succ0.99999\operatorname{diag}(\lambda_i),
\qquad V^T G V\succ0.99999I.$$

It also verifies $\min_i\lambda_i>0.006$ and $\|V\|<1.4$. Thus $V$ is
invertible and $\|z\|\le0.09701$ since $R^Tt=0$.
For the first two indices $i=0,1$, write
$z^T\Omega_i z=\|DVz\|_{w_i}^2/0.0165^2$ using the two weight vectors,
and for all other indices take $\Omega_i=I/0.09701^2$.
Each $z^T\Omega_i z\le1$.

Represent $F_3(Vz)=\sum C_{ijk} z_i z_j z_k$ with $C_{ijk}=C_{ikj}$.
Redistribute it as $\sum_i z_i A_i(z)$ by defining

$$A_i(z)=\sum_{jk}\frac{\lambda_i(C_{ijk}+C_{jik}+C_{kij})}
 {\lambda_i+\lambda_j+\lambda_k} z_j z_k.$$

The identity follows by permuting dummy indices. Set $\mu_i=0.04\lambda_i$
for $i=0,1$ and $\mu_i=0.365\lambda_i$ otherwise. Set
$\gamma_i=0.49999\lambda_i-\mu_i>0$.
Use $\mu_i z_i^2+z_i A_i(z)\ge-A_i(z)^2/(4\mu_i)$ and
$\gamma_i z_i^2\ge\gamma_i z_i^2 z^T\Omega_i z$.
The remaining quartic is

$$Q(Vz)-\sum_i\frac{A_i(z)^2}{4\mu_i}
+\sum_i\gamma_i z_i^2 z^T\Omega_i z.\tag{2}$$

The checker certifies it is nonnegative. This leaves quadratic margin at
least $0.000005\sum_i\lambda_i z_i^2\ge10^{-8}\|t\|^2$, proving (1).

### Verifying the matrix for (2)

The basis vector $b(z)$ has 1,275 entries
$b_{ij}=(2-\delta_{ij})z_i z_j$ for $0\le i\le j<50$. A symmetric quadratic
is linear in these entries using its upper triangle. `quadratic_rows`
collects the pair contributions as linear times quadratic for the cubic
and quadratic times quadratic for $Q$. `assemble` adds the negative squares,
then forms a symmetric Gram matrix on $b$.

The following redistribution preserves its quartic. Average the three
pairings $(ij,kl),(ik,jl),(il,jk)$ of any four indices, counting repeated
indices with multiplicity. For terms with exactly two occurrences of an
index from $\{0,1\}$, instead assign zero to the pairing joining these
two occurrences, and assign half the sum of all three pairings to each
of the other two. Indeed the contraction against $b(z)$ equals the sum
over all ordered indices, and the sum over their permutations is unchanged.
The final positive term of (2) uses
$z_i z_j=b_{ij}/(2-\delta_{ij})$ with unordered subscripts.
The resulting matrix passes the positive residual test described above.

The two tests certify neighborhoods only. Outside them further bounds
or a complete covering are still required.

## 4. Stationarity removes the fifth degree

For a **stationary** tuple with separation at least $0.58$ a further
sufficient condition is uniform chord error at most $0.013$ on all
69 labelled edges, with no additional norm test. This is the use case
for a hypothetical global minimizer. Run `python -B contraction/stationary.py`
after the alignment checks. The result at the candidate is unchanged.
At the saddle the lower bound is $243.8127613$, still exceeding the
incumbent.

First reuse the orientation, graph and matrix bounds from steps 1 and 2.
The angle derivative calculations are repeated for $\epsilon=0.013$,
giving $0.28$ and $0.066$ instead of $0.49$ and $0.105$. With
$\delta\le\sqrt{69}\cdot0.013<0.108$, step 1 now gives $d<0.300$.
The same interval argument in step 2 uses thresholds
$0.2,0.155,0.145,0.14$. Both weighted input norms are bounded by $0.013$.
The resulting certified bounds are

$$\kappa\le0.14,\qquad \|Dt\|_{w_i}<0.027,\qquad d\le0.195.$$

Since $DF(t)=0$, use the function
$\widehat F(t)=F(t)-DF(t)t/5$. Its value at the comparison tuple is
exactly $F(t)$. By homogeneity its degree-$j$ Taylor term is
$(1-j/5)F_j$. In particular the fifth-degree term vanishes identically.
This is the reason for taking the derivative *before* bounding the tail.

For the tail let $\mathcal D=x\partial_x+y\partial_y$. Reuse $G_0$
from step 3 and write $m=(1-x)^{-1}$. Its tail from degree five up is
exactly $x^4 a_1+x^2y^2 a_2+y^4 a_3$, where

$$a_1=xm,\qquad a_2=x(4-3x)m^2/2,\qquad
a_3=\frac{G_0-m-y^2 m^2/2}{y^4}-\frac14-\frac r8.$$

The quotient has a removable singularity at $y=0$. Each $a_i$ has
nonnegative coefficients starting in degree one, by the geometric and
binomial expansions. Apply $(\mathcal D/5-1)$ to this tail to account
for the absolute multipliers $j/5-1$ for $j\ge5$. Thus the new upper
bound uses coefficients
$A_i=((\mathcal D-1)a_i)(X,Y)/5$. They remain nonnegative and monotone.
Here $X,Y$ are formed with $0.14$ in place of $0.097$, and checked
against $0.3,0.2$ and $rY^2<0.06$, ensuring convergence.
The computation evaluates these expressions directly by differentiation,
using $\mathcal D a=y^2/\sqrt{1-ry^2}$ for
$a=(1-\sqrt{1-r y^2})/r$. In particular the first two coefficients
are $X^2/(5(1-X)^2)$ and $X^2(5-3X)/(10(1-X)^3)$.

The remaining modifications to step 3 are as follows.

* Build $H=0.6(D^2F(0)+RR^T)+\xi G$ with $\xi=0$ at the candidate
  and $\xi=0.01078$ at the saddle. Use $0.4 F_3$ and $0.2 F_4$
  before the new tail subtraction.
* Use the larger bounds $0.14001$ and $0.027$ in the matrices $\Omega_i$.
  The last 48 square completions take $\mu_i=0.39\lambda_i$.
  The verifier checks $\lambda_i>0.002$ throughout.
* The same Gram calculation now gives
  $F(t)-F(0)-0.8 DF(0)t+\xi\|Dt\|^2/2\ge5\cdot10^{-9}\|t\|^2$
  at stationary tuples. At the saddle subtract at most
  $10^{-9}\cdot0.195+0.00539\cdot0.14^2$ from $243.81286697$.
  At the candidate use the initial convex ball for $\|t\|<10^{-6}$,
  as before.
