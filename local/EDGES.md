# Stopping test on the 68 hull edges

Run `python3 local/check.py`, `python3 local/basin.py`, and
`python3 local/edges.py`. The last checker adds no data files.
All arithmetic is rational or uses the same outward intervals.

## Criterion

Let $\mathcal E$ consist of consecutive pairs around each polygon of
`faces.txt`, with duplicates removed. It has 68 edges, excluding the two
possible diagonals of the quadrilateral. If **one labeling** of unit vectors
$X$ satisfies

$$\delta^2=\sum_{ij\in\mathcal E}
\bigl(x_i\cdot x_j-p_i\cdot p_j\bigr)^2\le0.00009,$$

then $E(X)\ge E(X_*)$ with equality only on the orbit of $X_*$.
Equivalently the sum of squared errors in the **squared** edge chords
can be at most $0.00036$. There are no assumptions on the hull of $X$.
In particular a box giving a uniform bound of $0.00115$ on the
absolute dot-product error of each of these 68 edges passes this test.
For a search in chord lengths, a uniform absolute chord error of
$1/800=0.00125$ suffices. The checker verifies central edge chords
below $0.912$, so each dot-product error is then at most
$0.00125(0.912+0.00125/2)<0.00115$.

We may restrict to $E(X)\le243.813$, since $E(P)<243.813$ by the
[local certificate](README.md). We show $d(X,P)<0.021$ in this sublevel,
so the [larger basin certificate](BASIN.md) applies. The proof first finds
a coarse alignment from oriented triangles, then sharpens it using the
edge Jacobian.

## 1. Separation in the sublevel

Let $g$ be the degree-at-most-seven Hermite interpolant to
$f(x)=(2-2x)^{-1/2}$ at the four points $x=1-r^2/2$ for
$r=1.94,1.70,1.29,0.75$, matching values $1/r$ and derivatives $1/r^3$.
The interpolation remainder has sign $f^{(8)}(\xi)\prod_j(x-x_j)^2\ge0$
on $[-1,1)$, so $g\le f$. In the Legendre expansion
$g=\sum_{k=0}^7 b_k P_k$ with $P_k(1)=1$, `separation` verifies by rational
elimination that

$$b_k>0,\qquad g(1)<2.7,\qquad (625 b_0-25g(1))/2>243.5.$$

By the spherical harmonic addition formula each matrix
$[P_k(x_i\cdot x_j)]$ is positive semidefinite with diagonal one
(it is a positive multiple of a Gram matrix of degree-$k$ spherical
harmonic evaluations). Thus $g(x)\le g(1)$ on $[-1,1]$ and
$\sum_{i,j}g(x_i\cdot x_j)\ge625b_0$. Keeping the interpolation error
of just a closest pair, of distance $r_0$, gives
$E(X)>243.5+1/r_0-2.7$. Hence $r_0>0.30$ in our sublevel.

## 2. Triangle orientations

Take one of the 44 triangular faces and write $u=x_i\cdot x_j$,
$v=x_i\cdot x_k$, $w=x_j\cdot x_k$ and
$D=1-u^2-v^2-w^2+2uvw$. Each dot product lies in the interval of radius
$0.01$ about its central value. On that box `corner` encloses $D$ by a
mean value expansion about the center and checks $D>0$.
In the positively oriented orthonormal frame

$$F_{ij}(X)=\left[x_i,\frac{x_j-u x_i}{\sqrt{1-u^2}},
                     \frac{x_i\times x_j}{\sqrt{1-u^2}}\right]$$

the third vertex has coordinates
$(v,(w-uv)/\sqrt{1-u^2},\ \pm\sqrt D/\sqrt{1-u^2})$.
The sign is that of $\det(x_i,x_j,x_k)$.

For two triangles sharing $ij$, `edges.py` encloses the squared distance
between their third vertices when both signs agree, by taking both signs
positive in this formula. If the upper bound is less than $0.30^2$, the
two signs must differ, both for $X$ and for $P$. The checker joins those
two triangles and verifies that the resulting graph of 44 triangles is
connected. Thus the sign ratio
$\operatorname{sgn}(\det(x_i,x_j,x_k)/\det(p_i,p_j,p_k))$ is constant over
all triangular faces. It is independent of the order chosen within a
face. Reflect $X$ globally if needed so all signs match.

## 3. Coarse alignment by directed edge frames

For each directed edge $a=(i,j)$ let $Q_a=F_{ij}(X)F_{ij}(P)^T\in SO(3)$,
so $Q_a p_i=x_i$. Use the following undirected weighted graph on the 136
directed edges.

* A reversal links $(i,j)$ to $(j,i)$ with weight 3. The frame change has
  columns $(u,\sqrt{1-u^2},0)^T,(\sqrt{1-u^2},-u,0)^T,(0,0,-1)^T$.
  It depends on $\theta=\arccos u$ with $|\theta'|^2<3$ on each box.
* Each triangular corner $i$ of $ijk$ links $(i,j)$ and $(i,k)$ with
  weight 1. The frame change is a rotation about the first coordinate
  axis through the signed angle with magnitude
  $\phi=\arccos((w-uv)/\sqrt{(1-u^2)(1-v^2)})$.
  Its sign is fixed by step 2. Differentiation gives

$$\nabla\phi=\frac1{\sqrt D}
\left(\frac{v-uw}{1-u^2},\frac{u-vw}{1-v^2},-1\right).$$

The checker verifies $\|\nabla\phi\|^2<16$ on every relevant box.
For either kind of link, $\|Q_a-Q_b\|_F$ equals the Frobenius distance
between the two frame changes by orthogonal invariance. Its square is
$8\sin^2(\Delta\theta/2)\le2(\Delta\theta)^2$ or the same expression
in $\Delta\phi$. By the mean value bound each edge error occurs in just
one reversal and at most six corner estimates. Consequently

$$\sum_{ab}\omega_{ab}\|Q_a-Q_b\|_F^2
\le 2(3\cdot3+6\cdot16)\delta^2=210\delta^2$$

with each weighted link counted once.
For the graph Laplacian $L$ the checker proves
$10L-I+\mathbf1\mathbf1^T\succ0$ using integer fraction-free elimination
and the positive leading minor criterion. Hence on mean-zero vectors
$L\succeq0.1 I$. Applying this entrywise to $Q_a$ and their mean $\bar Q$
gives $\sum_a\|Q_a-\bar Q\|_F^2\le2100\delta^2$.

By averaging over $b$ there exists a directed edge $b$ with
$\sum_a\|Q_a-Q_b\|_F^2\le2\sum_a\|Q_a-\bar Q\|_F^2$.
For any two rotations the squared operator norm of their difference
is half the squared Frobenius norm, by the axis and rotation plane of
their relative rotation. Each vertex occurs at least five times as an
initial vertex. Therefore

$$5 d(X,P)^2\le\sum_{a=(i,j)}|x_i-Q_b p_i|^2
\le \tfrac12\sum_a\|Q_a-Q_b\|_F^2\le2100\delta^2.$$

This bound uses the given labeling and applies even if the distance is
minimized over orthogonal transformations alone. In particular with
these labels we can achieve an aligned distance $r\le\sqrt{420}\delta<0.2$.

## 4. Sharpening by the edge Jacobian

Optimally align with **these labels fixed**, and set
$D_i=x_i-p_i$, $a_i=|D_i|^2$, $r^2=\sum_i a_i$. In the chart from
[README.md](README.md) we have $t\in W$,
$D_i=T_i t_i-a_i p_i/2$, and
$\|t\|^2=\sum_i(a_i-a_i^2/4)\ge0.99 r^2$.
Let $J$ have edge rows
$(Jt)_{ij}=p_j\cdot T_i t_i+p_i\cdot T_j t_j$.
The checker verifies $J^TJ+RR^T\succ0.27 I$, hence
$\|Jt\|\ge\sqrt{0.27}\|t\|$ on $W$.

The exact edge dot-product difference minus $(Jt)_{ij}$ is
$D_i\cdot D_j-(p_i\cdot p_j)(a_i+a_j)/2$.
Its absolute value is at most $0.89(a_i+a_j)$ since the central
edge dot products have modulus below $0.78$. The maximum degree is six,
so

$$\sum_{ij\in\mathcal E}(a_i+a_j)^2\le
6\sum_i a_i^2+2\sum_{i<j} a_i a_j\le6r^4.$$

Thus $\delta\ge0.516r-2.2r^2$. The concave expression on the right
exceeds $\sqrt{0.00009}$ at both endpoints of $[0.021,0.2]$, so that
interval is excluded. We obtain $d(X,P)\le r<0.021$, as required.
