# Local certificate for 25 points

Run `python3 local/check.py` from the project directory. The checker uses only
Python's standard library. Its complete inputs are `center.txt` and `faces.txt`.
The argument below supplies the analytic steps. The result is local. It does
not exclude a lower minimum elsewhere.

The optional [larger basin certificate](BASIN.md) extends the energy
comparison to a radius of **0.021** and gives a stopping test on the
pairwise dot products. It adds `basin.py` and `modes.txt`.
The optional [68-edge test](EDGES.md) adds `edges.py` and permits a
certificate using just the sum of squared dot-product errors over the
edges of the reference hull. It does not assume the comparison
configuration has this hull.

The numerical [Cartesian coordinates](points.txt) are convenient for
experiments. Neither the coordinates nor the [discovery scripts](discovery/)
are used as proof inputs. The optional search script runs ten BFGS starts
with NumPy and SciPy. Its best seed was saved as `discovery/candidate.txt`.
The optional refinement script uses NumPy and mpmath to polish that seed
in the reflection-invariant subspace and compare with the stored center.
The proof checks all tangent directions without imposing reflection symmetry.

## Theorem

Let $P$ be the exact ordered rational center defined below. Write
$E(X)=\sum_{i<j}|x_i-x_j|^{-1}$ and

$$d(X,P)=\min_{Q\in O(3),\ \pi\in S_{25}}
\left(\sum_i |Qx_{\pi(i)}-p_i|^2\right)^{1/2}.$$

There is a strict local minimum $X_*$ modulo congruence and relabeling,
with $d(X_*,P)<10^{-50}$. Every critical configuration with
$d(X,P)\le 10^{-6}$ is equivalent to $X_*$. Every configuration in that
neighborhood has energy at least $E(X_*)$, with equality only on its orbit.

The first 80 decimal places, **truncated**, of both $E(P)$ and $E(X_*)$ are

```
243.81276029876573686843843553107353839662123862890472612656643511514683677063252552
```

The exact hull has 44 triangles and one quadrilateral, hence 68 edges.
Fourteen vertices have degree 5 and eleven have degree 6. The symmetry
group has exactly two elements, identity and a reflection. The separation
chord lies in $(0.677647941289,0.677647941290)$ and the covering chord in
$(0.519635713517,0.519635713518)$.

## Center and gauge

The first line of `center.txt` is $d=60$. Each following line contains two
integers representing $u,v$ after division by $10^d$. For each row set
$h=2/(1+u^2+v^2)$ and define

$$p=(h-1,hu,hv),\qquad
T=\begin{pmatrix}-hu&-hv\\1-hu^2&-huv\\-huv&1-hv^2\end{pmatrix}.$$

The columns of $T$ are an orthonormal tangent frame, by direct multiplication.
Use the chart $x_i(t)=p_i\sqrt{1-|t_i|^2}+T_i t_i$ and put $F(t)=E(X(t))$.
Here $t_i\in\mathbb R^2$ and $\|t\|$ denotes the Euclidean norm in dimension 50.
Define $R$ by rows $(p_i\times T_{ia})^T$ for each column $T_{ia}$.
We work on $W=\ker R^T$.

A relabeling and orthogonal transformation attaining $d(X,P)<1$ exist by
compactness. In this position the points have $p_i\cdot x_i>0$ and hence
are in the chart. The derivative of the squared distance under infinitesimal
rotations vanishes, giving
$\sum_i p_i\times x_i=R^T t=0$. Also $\|t\|\le d(X,P)$ by projection.
Thus the entire distance ball is represented in the corresponding ball of
$W$. This argument does not require the optimal alignment to be unique.

## Differential test

For $c=p_i\cdot p_j$, $r=\sqrt{2-2c}$, the function
$f(c)=(2-2c)^{-1/2}$ has first two derivatives $r^{-3},3r^{-5}$.
At zero, $D(x_i\cdot x_j)$ has blocks $T_i^T p_j,T_j^T p_i$ and its Hessian
has both diagonal blocks $-cI$ and off-diagonal block $T_i^T T_j$ and
its transpose. These formulas are used in `derivatives`.
All arithmetic enclosures have integer endpoints divided by $10^{126}$.
Products round both extrema outward and square roots use integer square
roots. Successive positive pivots and interval Schur complements prove

$$\|g\|=\|DF(0)\| <10^{-57},\qquad
D^2F(0)+RR^T - 0.0088 I\succ0.$$

The added term vanishes on $W$. Every central pair distance exceeds $0.677$.

### Hessian control near zero

For $\|t\|\le 10^{-6}$ all pair distances exceed $2/3$, since
$|x_i(t)-p_i|\le 2 |t_i|$. The first three derivative norms of each chart
block are bounded by $1.01,1.01,0.01$ respectively. Indeed they are bounded
by $(1-s^2)^{-1/2}, (1-s^2)^{-3/2},3s(1-s^2)^{-5/2}$ with $s=|t_i|$.
For increments $a,b$ write $n(a)^2=|a_i|^2+|a_j|^2$ for the pair in question.
The corresponding derivative bounds of $x_i-x_j$ have factors
$1.43,1.01,0.01$ times the product of the relevant $n$'s, by Cauchy–Schwarz.

For $U(y)=|y|^{-1}$, the first two derivative norms are $r^{-2},2r^{-3}$,
where $r=|y|$. Also
$|D^3U(y)[A,B,B]|\le6r^{-4}|A||B|^2$.
For unit $B$, the squared norm of $r^4D^3U(y)[\cdot,B,B]$ is
$9-18z^2+45z^4\le36$ with $z=B\cdot y/r$, by differentiation.
The chain rule now bounds each pair's $|D^3F(t)[a,b,b]|$ by

$$\left(6(3/2)^4(1.43)^3+
6(3/2)^3(1.43)(1.01)+(3/2)^2(0.01)\right)n(a)n(b)^2
<120\, n(a)n(b)^2$$

when the product is nonzero, and it vanishes otherwise. Summing uses
$n(a)\le\|a\|$ and $\sum_{i<j} n(b)^2=24\|b\|^2$. Integrating along the
segment from zero costs at most $2880\cdot10^{-6}$ in Hessian norm.
Consequently $F|_W$ is strongly convex with constant $\mu=0.005$ on this ball.

### Existence, uniqueness and energy

For every $t$ in the closed ball of $W$,

$$F(t)\ge F(0)-\|g\|\|t\|+\tfrac12\mu\|t\|^2.$$

The minimum on the ball is attained in its interior since the boundary
exceeds $F(0)$. Strong convexity gives a unique minimizer $t_*$ and no
other stationary point there. The inequality gives
$\|t_*\|\le2\|g\|/\mu<4\cdot10^{-55}$, so for $X_*=X(t_*)$ each
coordinate is within $10^{-50}$ of its central value. Alignment proves
the local minimum assertion in the full product of spheres. In particular
this is an unconstrained critical point on that manifold, and any other
critical point in the distance ball is stationary after restriction to $W$
and therefore equivalent. The energy decrease is bounded by
$\|g\|^2/(2\mu)<10^{-110}$. The checker compares the resulting enclosure
with the two consecutive decimal endpoints at 80 places.

## Symmetry and hull

All vertex labels start at zero. Negating the second stereographic
coordinate is a permutation $\sigma$ of the input rows. The spatial
reflection $S=\operatorname{diag}(1,1,-1)$ combined with $\sigma$ fixes $P$.
It preserves the chart norm and the horizontal condition
$\sum_i p_i\times x_i=0$. Hence it fixes the unique $X(t_*)$ exactly.
The intervals for single-site potentials $\sum_{j\ne i}|x_i-x_j|^{-1}$
are disjoint for any two vertices in different $\sigma$-orbits.
Every symmetry therefore fixes vertices 2 and 8 individually. They are
linearly independent, so only identity and this reflection are possible.

The reflected pairs $(0,22)$ and $(11,21)$ give two parallel segments
normal to the mirror plane, hence four coplanar vertices. On the box of
coordinate radius $10^{-50}$ the checker certifies all 45 listed supporting
planes. For each face the other vertices lie strictly toward the origin
with unnormalized determinant margin $>0.047$. For the quadrilateral the
fourth vertex lies exactly on the plane by the symmetry argument. All
vertices are extreme since they are distinct unit vectors. For a convex
three-polytope with 25 vertices, Euler's formula gives
$\sum_{\text{facets }f} (|f|-2)=46$. The listed facets already attain
this count. Thus no others exist and the number of incident facets equals
each vertex degree. The two possible added diagonals in a triangulation
are $(0,11)$ and $(21,22)$.

The origin is interior since every facet strictly separates it from the
exterior half-space. The smallest distance $h_0$ of a facet plane to the
origin is the radius of the largest centered ball in the hull, hence
$h_0=\min_{|y|=1}\max_i y\cdot x_i$. The covering chord is
$\sqrt{2-2h_0}$. Its enclosure and the minimum pair distance are checked
on the same coordinate box.
