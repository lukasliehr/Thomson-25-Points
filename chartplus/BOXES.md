# Stopping in all 300 unordered dot products

Use the hypotheses and labels of [the stereographic proof](README.md). In any matching let \(\delta_{ij}=x_i\cdot x_j-p_i\cdot p_j\), \(i<j\), and \(q=\|\delta\|_2\). The following conditions suffice for the corresponding conclusion of that proof.

| Label | Sufficient \(q\) alone | Alternative maximum \(q\) with projection check | Alternative span bound with inertia |
|---|---:|---:|---:|
| 0 | .357 | .575 | .032 |
| 1 | .374 | .584 | .033 |
| 429 | .509 | | .023 |
| 6066 | .567 | | .030 |

The [checker](box.py) defines two linear functionals \(A\delta\) in labels 0 and 1. In the middle column also require
\[
 \|A\delta\|+.027q^2+10^{-9}\le w_{\max},
 \qquad w_{\max}=.108\text{ or }.110 .
\]
The right column instead uses \(s=\|(I-H_P)X\|_F^2\) and the [inertia estimate](../rigorous/INERTIA.md). Here additionally require \(\|A\delta\|\le.099\) on 0 or \(\le.100\) on 1. No such restriction applies on 429 and 6066. Both \(s\) and the two components of \(A\delta\) are affine in dot products. The [single-statistic tests](LINEAR.md) are another option.

Run `python -B chartplus/box.py` after `chartplus/check.py`. The predicate `accepts(dots,label,perm)` takes Arb intervals on the sorted pairs and a permutation from reference labels to input labels, defaulting to identity. The optional `inertia=True` enables the right column. The separate `segment_accepts` uses the common labeling given by `MATCH`. The script checks, among other examples, boxes centered at the four dot vectors with respective uniform coordinate radii .0206, .0215, .0293 and .0327.

## Alignment from the Gram difference

Use the optimal orthogonal alignment, so \(P^TX\) is symmetric positive semidefinite. Write \(U=X-P,\ d=\|U\|_F,\ B=P^TP,\ C=P^TU,\ N=U^TU\), and \(Y=(P+X)/2\). The checked reference estimate is \(B\succ8.31 I\). Since \(Y^TU\) is symmetric,
\[
 q^2=\tfrac12\|YU^T+UY^T\|_F^2
     =\operatorname{tr}(Y^T Y N)+\|Y^TU\|_F^2
     \ge 8.31d^2/4.
\]
The last comparison uses \(4Y^TY\succeq B\). Expanding the same identity gives
\[
 q^2=\operatorname{tr}(BN)+\|C+N\|_F^2-\tfrac12\|N\|_F^2
     \ge (8.31-d^2/2)d^2 .
\]
The first estimate puts \(d^2<.2\) on the dot ranges in the table. The last expression increases there, proving the claimed ball and outer radius implications.

For the right column apply the [polar comparison](../focus/README.md#2-a-common-coordinate-span-and-an-orthogonal-alignment) with \(m=.425\) and the verified \(\|B-(25/3)I\|_F<.041\). It gives
\[
 d^2\le s+\frac{(m+.041+.817s)^2+s^2/3}{(\sqrt{25/3-m-s}+\sqrt{8.31})^2}.
\]
At the listed cutoffs this meets the outer radius on 0 and 1, and the unconditional radius on the other two labels.

## Linear approximation to the weak projections

For a row of \(W\) form the \(25\times3\) tangent field \(F\) with \(F_i=T_i W_i^T\) using its two entries at site \(i\). With \(V=PB^{-1}\) and \(Z=FV^T\) take the symmetric part of
\[
 (Z+Z^T-VP^TZ)/2
\]
as the matrix \(M\) for this row. The checker verifies \(\|2MP-F\|_F<10^{-9}\) and \(\|M\|_{\rm op}<.12\). Use \(2M_{ij}\) as the corresponding row of \(A\). Since
\[
 2\sum_{i<j}M_{ij}\delta_{ij}
 =2\langle MP,U\rangle_F+\operatorname{tr}(U^TMU),
\]
the joint error from \(Wt\) is at most \(\sqrt2(10^{-9}d+.12d^2)\). Also \(\|\tau-t\|\le d^3/(4\sqrt{1-d^2/4})\) and \(\|W\|_{\rm op}<1.00001\). Therefore \(\|W\tau-A\delta\|\le.222 d^2+10^{-9}\), which suffices for both projection tests.

## Segment tubes

In the common labeling `MATCH` the four dot vectors give the following three segment tubes. Each is contained in the union of the two applicable unconditional balls.

| Endpoints | Closed radius in 300 dimensions |
|---|---:|
| Candidate and 9050 | .219 |
| Candidate and 429 | .076 |
| 429 and 6066 | .360 |

Indeed for length \(L\) and radii \(a,b\), split the segment at distance \(x=(L^2+a^2-b^2)/(2L)\) from the first end. The checker proves \(0<x<L\) and compares the squared tube radius plus \(x^2\) with \(a^2\), and similarly at the other end. This covers the rounded ends as well. If the endpoints are \(p,q'\) and \(z\) is displacement from the midpoint, the interval predicate uses
\[
 \min\big(\|z+(q'-p)/2\|^2-a^2,\|z-(q'-p)/2\|^2-b^2\big)
 =\|z\|^2+L^2/4-(a^2+b^2)/2-\left|z\cdot(q'-p)+(b^2-a^2)/2\right|.
\]
For example, the midpoint box between the candidate and 9050 with dot radius .012 in every coordinate passes. The interpolation and box tests are covering assertions, including when some of the dot vectors in the boxes are unrealizable.
