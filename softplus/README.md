# Two-variable covers of four stationary neighborhoods

Let \(X\) be 25 distinct unit vectors, stationary for the sum \(E\) of the 300 unordered reciprocal chords. Assume \(E(X)\le E(P_0)\), with \(P_0\) the [rational feasible candidate](../local/README.md). Every global minimizer satisfies these assumptions. Use the same [four labeled references](../tube/centers.py) as in the earlier [stereographic comparisons](../chartplus/README.md).

**If one matching and orthogonal transformation puts \(X\) in any one of the following closed balls, \(X\) belongs to the candidate orbit.** The radius is the Frobenius norm \(\|X-P\|_F\) of the whole tuple, before dividing by five for the RMS displacement.

| Label | Center | Earlier unconditional radius | New radius | Radius in all 300 unordered dots, rounded down |
|---|---|---:|---:|---:|
| 0 | Candidate | .124 | **.2333** | .6714 |
| 1 | Saddle 9050 | .130 | **.2333** | .6714 |
| 429 | Saddle 429 | .177 | **.2205** | .6347 |
| 6066 | Saddle 6066 | .197 | **.2382** | .6854 |

The enlarged ball around 9050 contains a representative of the candidate. Its conclusion permits that orbit. The argument does not assume any triangulation, coplanarity or reflection symmetry of the trial.

* In a rotation slice with 47 coordinates, the proof compares the energy at nearby points chosen by **two** coordinates. It bounds all 45 other components simultaneously. The complete covers have 2,881 terminal planar rectangles.
* [The entry tests](ENTRY.md) include a radius-.250 tube about the entire tetrahedron of four matched dot vectors, a radius-.604 tube about the candidate–9050 segment in the same 300 coordinates, and cuts that use a single affine statistic. The separate [69-edge comparison](../reach/README.md) applies when fewer dots are available.
* A further projection test reaches aligned tuple radii .282 on both 430 references, .2333 on 429 and .2577 on 6066. A point outside the smaller balls in the table must have large enough projection onto a specified pair of modes.

This argument leaves the domain outside the certified regions open. It neither gives a global parameterization by two numbers nor removes a triangulation by itself.

## Replay

Run the [local theorem](../local/README.md), [separation proof](../marked/README.md) and, for the affine tests only, the [inertia estimate](../metricplus/INERTIA.md). Then from the repository root run

~~~sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python -B softplus/run.py --jobs 4
~~~

This command includes the [signed-tail calculation](SERIES.md), the [interval matrix tests](ARITHMETIC.md), all covers and the numerical entry tests. It uses the project Python packages, GCC with C++20 and ordinary IEEE binary64 arithmetic. The program builds a temporary shared library under this directory and removes it on exit. The four-job run takes about 43 seconds on Worldstream. The earlier large quartic checks in `chartplus` are not prerequisites. This program recomputes the four smaller ball comparisons in six checks. It imports the earlier data readers, constants, matching and arithmetic helpers.

## 1. A fixed stereographic gauge

Let \(P\) denote any of the four centers, with tangent frames \(T_i\) and rotation matrix \(R\) as in the [local proof](../local/README.md#center-and-gauge). Write
\[
 X_i(\tau)=\frac{(1-\|\tau_i\|^2/4)p_i+T_i\tau_i}{1+\|\tau_i\|^2/4},\qquad
 T_i\tau_i=\frac{2(I-p_i p_i^T)x_i}{1+p_i\cdot x_i}.
\]
Suppose there is an alignment with \(\|X-P\|_F\le d<1\). Choose an orientation maximizing \(\prod_i(1+p_i\cdot x_i)/2\) over the orthogonal group. The maximum is at least \(1-d^2/4>0\) by multiplying the row factors in the original alignment. Differentiating its logarithm under rotations gives \(R^T\tau=0\). Since \(\prod_i(1+\|\tau_i\|^2/4)\) is the reciprocal of the maximized product,
\[
 \|\tau\|\le d/\sqrt{1-d^2/4}.
 \tag{1}
\]
The inverse stereographic map is 1-Lipschitz in the full norm, by its row differential of norm \(1/(1+\|\tau_i\|^2/4)\). In particular \(\|X(\tau)-P\|_F\le\|\tau\|\).

In [proof.py](proof.py), `base` projects a trial matrix into \(\ker R^T\) using \(I-R(R^TR)^{-1}R^T\). The resulting \(50\times47\) matrix \(V\) satisfies \(I\prec V^T V\prec1.00001I\). It spans the slice since \(R\) has rank three. Put
\[
 \tau=Vz,\qquad z=(w,s)\in\mathbb R^2\times\mathbb R^{45},
 \qquad \|s\|_m^2=\sum_{i=2}^{46}m_i z_i^2 .
\]
The first two columns are based on the two weakest tangent Hessian modes. Their seeds are the two [earlier](../chartplus/axis0.txt) [axis files](../chartplus/axis1.txt) divided by \(10^{10}\), and [axis429.txt](axis429.txt) or [axis6066.txt](axis6066.txt) divided by \(10^{11}\). The positive weights \(m_i\) are proposals from rounded eigenvalues. All assertions use the actual checked basis and positive weights. No exact eigenvector relation is assumed.

## 2. Selecting a half-plane

The finite relabelings `PERMS` in [domain.py](domain.py), together with identity, allow the cover to start at \(w_0\ge-.0001\). The references may only be approximately symmetric. Here are the error estimates.

Each tested isometry \(J\) acts by a row permutation and a fixed spatial orthogonal map. The verifier obtains the latter by orthonormalizing two proposed columns and taking a signed cross product. Let \(B\) have rows \(T_i(V_{2i,0},V_{2i+1,0})^T\). The tests give
\[
 \|JP-P\|_F<10^{-8},\qquad
 \Big\|\sum_J J^*B\Big\|_F<10^{-7},\qquad P^TP\prec8.4 I.
\]
Write \(U\) for the tangent field with rows \(T_i\tau_i\) in the gauge of (1). Some \(J\) has \(\langle B,JU\rangle_F\ge-10^{-7}\|U\|_F\). Use that \(J\) on the tuple. The tangent field at \(JP\) is exactly \(JU\) and is in the corresponding rotation slice, also for improper orthogonal maps.

On rows with \(\|x-p\|<.3\), the map \(2(I-pp^T)x/(1+p\cdot x)\) has difference bounds 3 times the reference displacement and 2 times the point displacement. Subtract the fractions, use both denominators \(>1.95\), and \(\|pp^T-qq^T\|\le2\|p-q\|\). Thus changing \(JP\) back to \(P\) costs at most \(3\cdot10^{-8}\) in the field. The norm of the sum of the reference cross products with this field is below \(5\cdot3\cdot10^{-8}+10^{-8}\|U\|_F<2\cdot10^{-7}\).

A rotation of angle at most \(10^{-7}\) restores the gauge. Indeed the negative logarithm of the product above has initial rotational gradient norm below \(10^{-7}\). Along a unit-speed rotation about \(v\) its second derivative is at least
\[
 \sum_i\frac{p_i\cdot x_i-(p_i\cdot v)(x_i\cdot v)}{1+p_i\cdot x_i}
 \ \ge\ (25-8.4)/2-5(.3)/1.95>7.
\]
For the last bound split each numerator into \(1-(p_i\cdot v)^2\) and an error bounded by \(\|x_i-p_i\|\). The total distance stays below .3 by (1), the alignment error and the maximal rotation displacement \(5\cdot10^{-7}\). Every radial derivative points outward on the boundary of this rotation ball, so an interior critical point exists. The total change in the field from \(JU\) is below \(2\cdot10^{-6}\).

In the restored orientation \(\langle B,T\tau\rangle_F=(V^TV z)_0\) differs from \(w_0\) by at most \(10^{-5}\|z\|\), with \(T\tau\) denoting the block tangent field. This proves the claimed half-plane bound. The enlarged norm in (1), including \(2\cdot10^{-6}\), is below the window \(K_0\) in the table below. This step reduces the required orientations of the cover. No trial is assumed invariant under a relabeling.

## 3. Comparisons at a center

Let \(F(z)=E(X(Vz))\), let \(c\) be a comparison center, and let \(v=z-c\), \(\|v\|\le K<1\). The [series estimates](SERIES.md) apply to the stationary value
\[
 F(c+v)-DF(c+v)v/5=F(c+v).
\]
Write \(g=DF(c)\), \(H=D^2F(c)\). With the specified symmetric correction matrix \(P_*\), the [matrix proof](ARITHMETIC.md) gives
\[
 E(X)-F(c)-.8g\cdot v+\tfrac12 v^T P_* v
 \ \ge\ 9\cdot10^{-9}\|v\|^2 . \tag{2}
\]
The [station table](stations.txt) contains 13 integers per row. The first is the label. Divide the remaining entries by 1,000. They give, in order,
\[
 c_0,c_1,K,\beta,\eta,\mu_{\rm weak},\mu_{\rm rest},p,\omega,\rho,M,\alpha.
\]
The four entries after \(\eta\) describe the matrix comparison. [reference.py](reference.py) proposes the remaining 45 coordinates of \(c\) by a Newton iteration, fixing \((c_0,c_1)\). They are accepted as exact dyadic values of the proposed floats. The checker uses the actual interval gradient, including \(\|g_s\|<10^{-9}\).

**Initial balls.** `inner` in [proof.py](proof.py) uses the smaller radii .124, .130, .177 and .197 and (1). At \(c=0\) use the additional scalar correction \(b I/K^2\) with \(b=0,.000212,.001880,.005210\) respectively. This charges at most \(b/2\) in (2). For the nonzero labels the checker verifies \(F(0)-b/2-10^{-9}>U_*=243.812760299\) and \(\|g\|<10^{-9}\). On label 0 use \(E(X)\le F(0)\) and \(\|g\|<10^{-18}\). The [local uniqueness result](../local/README.md) handles \(\|X-P_0\|_F\le10^{-6}\). Otherwise the margin in (2) dominates the linear error. Any further correction must therefore be strictly positive on a contender outside the candidate orbit. For 0 and 1 a preliminary correction
\(\eta(\rho\|w\|^2-\|s\|_m^2)\)
in the quadratic form gives a cone restriction, used for the last tail estimate. The final passes have only the scalar correction, so they give the contradiction. The other labels have one pass each.

**Larger cones.** Rows with \(\rho>0\) use \(c=0\) and \(z^T P_*z=\eta(\rho\|w\|^2-\|s\|_m^2)\), without the scalar correction. Outside the initial balls (2) gives
\[
 \|s\|_m^2\le \rho\|w\|^2-2b_0/\eta,\qquad
 b_0=\begin{cases}0&\text{label 0},\\ F(0)-U_*-10^{-9}&\text{other labels}.\end{cases}
 \tag{3}
\]
If \(M>0\), the preceding cone with slope \(M\) is used only to sharpen the tail. The order and radii of these dependencies are checked. The extra cones in [entry.py](entry.py) use the same method.

**Shifted centers.** The remaining rows use \(v^T P_*v=\beta\|w-c_w\|^2-\eta\|v\|^2\) with \(\beta>\eta\ge0\). They require \(\|v\|\le K\) and, when \(M>0\), \(\|s-c_s\|_m\le M\). By (2) every contender must satisfy
\[
 0\ge F(c)-U_*-10^{-9}+.8g_w\cdot(w-c_w)
       -\tfrac12(\beta-\eta)\|w-c_w\|^2+\tfrac12\eta\|s-c_s\|^2 .
 \tag{4}
\]
Both the sign and the size of the two remaining gradient components matter here.

## 4. Covering the weak plane

[domain.py](domain.py) starts with the rectangle \([-.0001,K_0]\times[-K_0,K_0]\). It bisects the longer side, including each midpoint in both children. Any unresolved rectangle is a failure.

| Label | Window \(K_0\) | Matrix checks including initial and extra cones | Terminal rectangles |
|---|---:|---:|---:|
| 0 | .235 | 42 | 763 |
| 1 | .235 | 30 | 803 |
| 429 | .222 | 31 | 671 |
| 6066 | .240 | 19 | 644 |

On a rectangle put \(q_- \le\|w\|^2\le q_+\) using the exact coordinate extrema. Discard if \(q_->K_0^2\). Use (3) at \(q_+\) to bound \(\|s\|_m^2\) from above. After division by the smallest weight, take the minimum with \(K_0^2-q_-\) as an upper bound \(S^2\) on \(\|s\|^2\). Negative bounds are impossible. If \(S^2+q_+\) is below the squared initial radius divided by \(1.00001^2\), the initial ball applies. Otherwise \(s_{\min}=\sqrt{\max(0,(\mathrm{initial\ radius}/1.00001)^2-q_+)}\) is a valid lower bound on \(\|s\|\) outside that ball.

For each shifted center check both of its domain bounds by the triangle inequality and coordinate extrema. When admitted, minimize the first four terms on the right of (4) at coordinate endpoints by separable concavity, obtaining a lower bound \(L\). The last term is at least \(\eta\max(0,s_{\min}-\|c_s\|)^2/2\). A positive total closes the box. Otherwise, when \(\eta>0\), update
\[
 S\ \leftarrow\ \min(S,\ \|c_s\|+\sqrt{\max(0,-2L/\eta)}).
\]
Revisit the remaining tests after a decrease. A five-pass limit cannot create a success.

One more test uses a permuted and orthogonally transformed reference \(Y\) with stereographic coordinate \(t\) in the present chart. With \(a=V^T t\), \(\epsilon=\|Va-t\|\), direct 1-Lipschitz comparison gives
\[
 \|X-Y\|_F\le1.00001\sqrt{\|w-a_w\|^2+(S+\|a_s\|)^2}+\epsilon .
\]
Use the new radii only for labels earlier in the displayed order and the initial radii for later labels. All four initial tests precede this argument logically. This proves the four claims successively and avoids circular use of any enlarged ball.
