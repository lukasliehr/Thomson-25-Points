# Entering the enlarged regions

Use the hypotheses and simultaneous conclusion of [the closest-chart proof](README.md). [entry.py](entry.py) provides affine and quadratic tests on the 300 unordered dot products, including entry for entire closed interval boxes. Its checks are included in `run.py`.

For the subsequent enlargement to .21870, .20045 and .20104 see [the eight-shell proof](../bridge/cover/README.md). The values below are retained for older certificates and their normalization.

## Affine cutoffs

Use the [stationary inertia bounds](../metricplus/INERTIA.md). For each row the matrix \(M\) is a single reference or the equally weighted mean of the listed aligned references. Define
\[
 J_M=I-M(M^TM)^{-1}M^T,\qquad
 s_M=\|J_M X\|_F^2=22+2\sum_{i<j}(J_M)_{ij}\,x_i\cdot x_j .
\]
Each of these six inequalities separately implies the candidate orbit.

| Argument to `price` | \(M\) | Sufficient upper bound on \(s_M\) |
|---|---|---:|
| `0` | Candidate | .11355 |
| `1` | 9050 | .11356 |
| `429` | 429 | .10400 |
| `6066` | 6066 | .10449 |
| `"midpoint"` | Mean of candidate and 9050 | .10360 |
| `"mean"` | Mean of all four references | .07055 |

Single centers use their native labels. The midpoint is exactly `chartplus.linear.midpoint()[0]` from the [two-reference test](../chartplus/LINEAR.md). For the four-reference mean use [the common matching and alignment](../softplus/entry.py). `price(key)` returns the constant, 300 coefficient intervals in lexicographic order and the cutoff. `affine_accepts(dots,key)` expects a dictionary of Arb intervals keyed by the sorted pairs. Any relabeling may be tested with its corresponding input order.

For verification repeat [the polar comparison](../softplus/ENTRY.md#one-affine-functional). Write \(B=M^TM,\ b=25-\operatorname{tr} B,\ m=\|B-\operatorname{tr}(B)I/3\|_F\). If \(B\succ\mu I\) and \(s_M\le s\), set \(e=\max(|b|,|b-s|)\). With the fixed alignment,
\[
 \min_{O\in O(3)}\|X-MO\|_F^2
 \le s+\frac{(.274+m+.817s)^2+e^2/3}
 {(\sqrt{\mu}+\sqrt{25/3-.1934-s})^2}.
\]
Indeed the part of \(X\) orthogonal to the column span of \(M\) has squared norm \(s_M\). The Gram matrix of the other part is \(X^TX-X^T J_M X\), with least eigenvalue above \(25/3-.1934-s\). Its trace differs from that of \(B\) by \(b-s_M\). Comparing the square roots as in the earlier proof yields the bound. The checker adds \(b\), equal to the mean squared distance of the reference tuples to \(M\), and obtains a number below the mean of their squared enlarged radii. One reference ball must apply.

The affine midpoint test covers the whole ambient radius-.220 tube about its segment. The affine four-reference test covers the ambient radius-.049 tube about its tetrahedron. These claims follow by checking the norm of the projection of each vertex plus the stated radius against the square root of the cutoff. Use convexity and \(\|J_M\|_{\rm op}\le1\).

## Ball and tube comparisons

The [Gram identity](../chartplus/BOXES.md#alignment-from-the-gram-difference) converts an aligned radius \(r\) at \(P\) to a radius \(r\sqrt{\mu-r^2/2}\) in the 300 dots, using \(P^TP\succ\mu I\). The preliminary branch check reduces to \(4r^2<1\). These tests need no inertia bound.

| Label | \(\mu\) | Dot radius rounded down |
|---|---:|---:|
| 0 | 8.315 | .98955 |
| 1 | 8.315 | .98955 |
| 429 | 8.311 | .94720 |
| 6066 | 8.329 | .94823 |

In the common matching take the convex hull of all four reference vectors in the indicated space or the segment from 0 to 1. The **entire** closed neighborhood at each radius below is covered. The ambient comparisons use the [four aligned tuples](../softplus/entry.py).

| Coordinates | Tetrahedron radius | Candidate–9050 segment radius |
|---|---:|---:|
| 300 unordered dots | **.750** | **.945** |
| 75 ambient entries | .261 | .329 |

For each case `tube` checks a center \(c\) with \(\|p_j-c\|^2+\rho^2<r_j^2\) at every vertex, where \(p_j\) is the corresponding reference vector and \(r_j\) its ball radius. If \(\|y-\bar p\|\le\rho\) with \(\bar p=\sum a_j p_j\) a convex combination, then
\[
 \sum a_j(\|y-p_j\|^2-r_j^2)=
 \|y-\bar p\|^2+\sum a_j(\|p_j-c\|^2-r_j^2)-\|\bar p-c\|^2<0.
\]
This gives entry into one ball. The dot-space predicate `gram_accepts(dots,weights)` uses \(c=\bar p\) with any nonnegative integer weights normalized by their positive sum, ordered \(0,1,429,6066\). It uses the common matching from [chartplus](../chartplus/box.py). No realization of every interpolated vector is required.
