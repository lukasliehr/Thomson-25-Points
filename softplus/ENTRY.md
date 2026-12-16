# Entry tests on pairwise dots

Use the stationary energy hypotheses and all four conclusions of [the planar proof](README.md). Every test here is sufficient for the candidate orbit. The functions in [entry.py](entry.py) use the common labeling defined by [MATCH](../chartplus/box.py). For another matching relabel the input first. In a dictionary `dots`, each of the 300 keys is an unordered pair \(i<j\) and its value is an Arb enclosure of \(x_i\cdot x_j\).

The full `python -B softplus/run.py --jobs 4` checks all implications. Running `entry.py` by itself assumes the large matrix results, including the additional cone passes in `verify_outer`.

## Direct tests and outer projections

Use \(P\) for the corresponding reference in its own labeling. Write
\[
 q^2=\sum_{i<j}(x_i\cdot x_j-p_i\cdot p_j)^2,\qquad
 d=\min_{O\in O(3)}\|X O-P\|_F,\qquad
 b(r)=(8.31-r^2/2)r^2.
\]
For \(q\) in the ranges below the [Gram comparison](../chartplus/BOXES.md#alignment-from-the-gram-difference) gives \(q^2\ge b(d)\). Indeed the same calculation with the exact reference inequality \(P^TP\succ8.31 I\) gives \(q^2\ge8.31d^2/4\), hence \(d^2<1\). This is in the increasing range. Thus \(q^2\le b(r)\) guarantees \(d\le r\).

The first option of `accepts(dots,label)` is the direct test \(q^2\le b(r)\) for the unrestricted aligned radius \(r\) of each label. The table gives a second option using two linear functionals of the dots. Each row specifies an outer radius, the stereographic window \(K\), and a lower bound on the weak coordinate norm of an outer contender outside its unrestricted ball.

| Label | Maximum \(q\) | Outer aligned radius | \(K\) | Required \(\|w\|\) outside the inner region | Sufficient upper bound on the two linear forms jointly |
|---|---:|---:|---:|---:|---:|
| 0 | .810 | .282 | .285 | \(>.081\) | .062 |
| 1 | .810 | .282 | .285 | \(>.084\) | .065 |
| 429 | .671 | .2333 | .235 | \(>.101\) | .088 |
| 6066 | .741 | .2577 | .260 | \(>.157\) | .141 |

For this option do not apply the half-plane relabeling. Use the original stereographic gauge with \(\|z\|\le\|\tau\|\le K\) by (1) of the main proof. Outside the unconditional radius \(r\), \(\|z\|>r/1.00001\). The extra instances of (3) force
\[
 \|w\|^2\ge \frac{\min_i m_i\,(r/1.00001)^2+2b_0/\eta}{\min_i m_i+\rho},
\]
where the minimum is over the 45 strong indices. This gives the penultimate column. These bounds are necessary for any different orbit in the outer ball.

For each of the first two columns of the original chart basis \(V\), form the tangent field \(F\) with rows \(T_i (V_{\cdot,j})_i\). With \(C=P(P^TP)^{-1}\), \(Z=FC^T\), use the symmetric part of \((Z+Z^T-CP^TZ)/2\) as the symmetric matrix \(L\) for that column. The corresponding linear measurement is \(2\sum_{i<j}L_{ij}(x_i\cdot x_j-p_i\cdot p_j)\). The routine `reference` verifies \(\|2LP-F\|_F<10^{-9}\) and upper bounds \(n\) on the root sum of squares of the two operator norms of \(L\).

Writing \(U=X-P\) in the chosen orientation, the measurement equals \(2\langle LP,U\rangle+\operatorname{tr}(U^TLU)\). Use \(\|U\|\le K\), \(\|V^TV-I\|<10^{-5}\), and \(\|\tau-t\|\le K^3/4\) for \(t_i=T_i^Tx_i\). Together the two measurements differ from \(w\) by at most
\[
 10^{-5}K+1.00001 K^3/4+10^{-9}+nK^2 .
\]
This plus the last column is strictly below the required weak amplitude.

## Convex hulls of reference vectors

In the common labeling let \(p_i\) now denote **whole reference vectors**. In the 300-dimensional case these are the unordered dot lists, and the squared ball radii \(a_i\) are \(b(r_i)\). In the 75-dimensional case the vectors are the reference tuples aligned to the candidate by the computed orthogonal maps, and \(a_i=r_i^2\).

The closed Euclidean neighborhood of the entire tetrahedron of four references is covered at radius **.250 in 300 dimensions**, and at radius **.084 in 75 dimensions**. The segments have larger dot radii.

| End labels | Radius in 300 unordered dots |
|---|---:|
| 0 and 1 | .604 |
| 0 and 429 | .494 |
| 0 and 6066 | .458 |
| 1 and 429 | .259 |
| 1 and 6066 | .433 |
| 429 and 6066 | .525 |

The candidate–9050 segment in ambient tuple coordinates has radius .209 as well. The radii refer to Euclidean distances to the indicated sets. The assertion includes the endpoints and vertices.

For the proof the routine `tube` checks a single weighted center \(c\) with \(\|p_i-c\|^2+r^2<a_i\) at each relevant vertex. Given any convex combination \(m=\sum\lambda_i p_i\) and \(\|y-m\|\le r\),
\[
 \sum_i\lambda_i(\|y-p_i\|^2-a_i)
 =\|y-m\|^2+\sum_i\lambda_i(\|p_i-c\|^2-a_i)-\|m-c\|^2<0.
\]
Some endpoint comparison therefore applies. There is no assumption that all the interpolated dot vectors are realizable. The predicate `mixture_accepts(dots, weights)` tests the first equality with \(c=m\) for arbitrary nonnegative integer weights normalized by their sum. It includes a test of a dot box with uniform half-width .014 around the proposed tetrahedron center.

## One affine functional

For this last result also use the [graph-independent inertia bound](../metricplus/INERTIA.md). With the same common matching and alignment as for the ambient tubes, take \(M\) to be the indicated reference or the midpoint of the two. Put \(J=I-M(M^TM)^{-1}M^T\). The following upper bounds on a **single affine statistic** suffice.
\[
 s=\|JX\|_F^2=22+2\sum_{i<j}J_{ij}\,x_i\cdot x_j .
\]

| Reference labels | Sufficient upper bound on \(s\) | Ambient radius covered by that statistic |
|---|---:|---:|
| 0 | .0505 | .224 |
| 1 | .0505 | .224 |
| 429 | .0450 | .212 |
| 6066 | .0535 | .231 |
| 0 and 1 | .0406 | .100 |
| 0 and 429 | .0264 | .0145 |
| 429 and 6066 | .0305 | .036 |

Use `price(labels)` for the constant, coefficients and cutoff, or `affine_accepts(dots,labels)` for an interval box. The default is `(0,1)`. The last column covers the whole segment for two labels. This follows by the triangle inequality for \(JX\), convexity between the endpoints and \(\|J\|_{\rm op}\le1\).

For the energy conclusion write \(B=M^TM,\ b=25-\operatorname{tr} B,\ m=\|B-\operatorname{tr}(B)I/3\|_F\). Here \(b\) is the mean squared distance of these one or two references to \(M\). Decompose \(X=MA+Z\) with \(Z=JX\) and set \(D=X^TX-Z^TZ=A^T B A\). We have \(B\succ8.15 I\), \(D\succeq (25/3-.194-s)I\). Take a polar decomposition \(B^{1/2}A=O D^{1/2}\). Then
\[
 \|X-MO\|_F^2=s+\|D^{1/2}-(O^T B O)^{1/2}\|_F^2
 \le s+\frac{(.274+m+.817s)^2+(b-s)^2/3}
 {(\sqrt{8.15}+\sqrt{25/3-.194-s})^2}.
\]
This uses the [square-root difference inequality](../focus/README.md#2-a-common-coordinate-span-and-an-orthogonal-alignment), the trace difference \(b-s\), and \(\|Z^TZ-sI/3\|_F\le\sqrt{2/3}\,s\). The code takes the larger absolute trace difference at zero and the cutoff. The upper bound plus \(b\) is less than the mean of the corresponding squared aligned radii. By expanding the sum of squared distances to the actual references after the same orthogonal map, one of the unconditional comparisons follows.
