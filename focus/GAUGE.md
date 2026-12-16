# One chart for every remaining map

Use the rational center $P$ of [graph 430](../contraction/README.md), with 25 unit rows, and the same label matching as in the [alignment proof](README.md). Every putative global minimizer admits a matching and orthogonal transformation for which
$$
\max_i\|x_i-p_i\|<.58,\qquad
\sum_i\|x_i-p_i\|^2<25(.275)^2,\qquad P^TX=X^TP\succ0.
$$
This uses the optimal orthogonal alignment for the fixed matching. In particular there is one chart, independent of which of the [37 words](../rigorous/left.txt) is being considered, in which
$$
x_i=\sqrt{1-\|t_i\|^2}\,p_i+T_i t_i,\qquad
R^T t=0,\qquad \max_i\|t_i\|<.556,\qquad
\|t\|<1.375 .
$$
Here $T_i$ is an orthonormal tangent frame and $R$ encodes infinitesimal rotations in these frames. The linear gauge has rank three since the $p_i$ are not all parallel. The 47-dimensional slice is still larger than the domains on which [the local energy tests](../reach/README.md) settle the comparison.

Run `python -B focus/individual.py --jobs 12` after the 37-map and [inertia](../rigorous/INERTIA.md) proofs, `focus/check.py` and `focus/rows.py`. The computations for 430 and 429 are reused. The new price check covers each of the other 35 maps and each of the 25 labels.

## Common alignment

Write $B=P^TP$, $J=I-PB^{-1}P^T$, $Z=JX$ and $s=\|Z\|_F^2$. The [existing row inequality](README.md) is applied to $\|Z_i\|^2+s/25$. Its right side is a constant plus a linear combination of pairwise dot products. The new [row certificates](individual.xz) bound this quantity below .307 for every required pair of a map and a vertex. The previous 50 tests use the stronger budget .29431.

[The driver](individual.py) checks the permutations against the earlier alignment witnesses, one for each map. A row is specified by a one-bit mask. Each has a full binary tree. The 69 edge intervals start at $[.580,1.175]$ and both closed children are visited at every cut. The [C++ price routine](rowproof.cpp) receives all 69 bounds on each leaf with the corresponding integer matrix and slope. The calculations use 1,107 leaves for the 875 new rows, with 9 rows requiring subdivisions. Coefficients were quantized to multiples of $2^{-18}$, stored in the same integer fields at scale $2^{26}$ and checked after quantization. No optimization step is needed at replay.

Use the [joint eigenvalue bound](README.md) with the .425 inertia estimate. With $K=X^TX-Z^TZ$ take $B^{-1/2}P^TX=O K^{1/2}$. The 35-by-1,765 interval test gives
$$
\|x_i-p_iO\|<.579\quad\text{for every }i .
$$
The same $O$ works for all rows, and the RMS error is below .275 by the earlier proof.

## Passing to the optimal rotation gauge

Set $V=XO^T$, $C=O K^{1/2}O^T$ and $q=25/3$. Then $P^TV=B^{1/2}C$. The bounds on the reference and the aligned tuple give
$$
\|B^{1/2}-\sqrt q I\|_F<.007,\qquad
lI\preceq C\preceq hI,\quad
l=\sqrt{q-.348-1.765},\quad h=\sqrt{q+.348}.
$$
The first inequality follows by factoring the difference of the eigenvalues from $q$ and using $B\succ8.29I$, $\|B-qI\|_F<.04$. Write $P^TV=S+T$ with $S$ symmetric and $T$ skew. Then
$$
S\succeq \alpha I,\quad \alpha=\sqrt q\,l-.007h>7,\qquad
\|T\|_F<.007(h-l)/2 .
$$
Indeed the skew part comes only from the product of $B^{1/2}-\sqrt q I$ with $C-(h+l)I/2$. This gives the last bound using the Frobenius norm of the first factor and operator norm of the second.

Let $Q$ be the orthogonal polar factor of $P^TV$, which is invertible by the preceding positive symmetric part. It maximizes the Frobenius inner product with $P^TV$ on the orthogonal group. Comparing to the identity gives
$$
\frac{\alpha}{2}\|Q-I\|_F^2
\le \langle S,I-Q\rangle\le \langle T,Q-I\rangle
\le\|T\|_F\|Q-I\|_F.
$$
The first comparison uses $(I-Q)(I-Q)^T=2I-Q-Q^T$. Therefore $\|Q-I\|_F<.0005$. Replacing $V$ by $VQ^T$ cannot increase the sum of squared displacements. Each individual displacement is below $.579+.0005<.58$, and $P^TVQ^T$ is symmetric positive definite.

For chord displacement $d_i<.58$, $p_i\cdot x_i=1-d_i^2/2>0$ and $\|t_i\|^2=d_i^2(1-d_i^2/4)$. Finally symmetry of $P^TX$ says $\sum_i p_i\times x_i=0$, exactly the displayed gauge. These are simultaneous constraints on a possible minimizer, without an assumption of reflection symmetry.
