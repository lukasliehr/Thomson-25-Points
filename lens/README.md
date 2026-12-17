# Global exclusions in distance

The input consists of the [19 possible triangulations](../refined/left.txt) of a minimizing hull, the [geometric bounds](../joint/README.md) on the pairs, [support](../globalplus/SUPPORT.md) and [stationary inertia](../metricplus/INERTIA.md). Use the same unordered Coulomb energy and $U=243.8127603$ as in the [spline comparison](../consistency/README.md). Every minimizer has energy strictly below $U$.

There are three related conclusions.

* [A test in the actual edge lengths](CORRIDOR.md) forces the candidate orbit throughout a closed tube of uniform half-width **.036** about an infinite line in 69 dimensions. It needs 29 separate integer comparisons. [Removing the prescribed labeling](CORRIDOR.md#removing-the-correspondence-on-the-segment) takes another 21 comparisons and applies to the segment at half-width .028.
* The two covers below put every minimizer in an explicit finite list of balls up to orthogonal transformations. **142 regions** suffice for joint radius **.911**. The second cover uses **1,779 regions** for radius **.819**. The centers vary by region and need not be stationary.
* [Projection onto four fixed references](UNION.md) uses exactly the quantity that enters the [enlarged local proof](../arcglobal/ENTRY.md). The [first harmonic](GRAM.md) excludes 253 further regions. Any different minimizing orbit would have to satisfy $1<\rho<7.885$.

Run the following from the root after the prerequisites and the [four local comparisons](../arcglobal/README.md). The last command includes the more expensive part of the proof. The [driver](replay.sh) also verifies the [39-length reduction](../net/README.md).

~~~sh
python -B lens/corridor.py --jobs 8
python -B lens/unlabelled.py --jobs 8
python -B lens/check.py --jobs 12
python -B lens/check.py --fine --jobs 12
python -B lens/union.py --jobs 12
~~~

## A linear inequality for distance

Write $X$ for the matrix of unit rows and let $P$ be any rank-three reference matrix with 25 rows. Put $H=P(P^TP)^{-1}P^T$ and $t_{ij}=x_i\cdot x_j$. Then
$$
 s_P(X)=\|(I-H)X\|_F^2=22-2\sum_{i<j} H_{ij}t_{ij}.
$$
The diagonal contributes 22 since $H$ is a rank-three projector. The same affine formula holds for an average of the errors, with the corresponding average of the projectors. All three comparisons use this fact.

The [integer verifier](price.cpp) uses $\beta=b/10^5>0$ and approximations $\widehat H_{ij}$ on the $10^{-9}$ grid. In the [spline proof](../consistency/README.md#inequality), replace the pair cost $1/r$ by
$$
 1/r+2\beta\widehat H_{ij}(1-r^2/2).
$$
Thus the maximized function for the pair gets the additional linear term $-2\beta\widehat H_{ij}t_{ij}$. The change to its derivative with respect to the chord is $2\beta\widehat H_{ij}r$. The diagonal, angle, pressure and transfer calculations are unchanged. Subtract $22\beta$ with directed rounding. If the returned integer is $m$, then
$$
 E-\beta\left(22-2\sum_{i<j}\widehat H_{ij}t_{ij}\right)\ge m/2^{42}.
$$
The [driver](check.py) computes every coefficient in real ball arithmetic and verifies $|H_{ij}-\widehat H_{ij}|<5.1\cdot10^{-10}$. Since there are 300 pairs and $|t_{ij}|\le1$, we can use
$$
 q=(U-m/2^{42})/\beta+600(5.1\cdot10^{-10})
$$
as a strict upper bound on the error. A negative upper bound excludes the region. All comparisons before taking square roots use rational arithmetic. The printed decimal diagnostics have no role in the verdict.

The [spline verifier](../consistency/proof.h) accepts an adjustable column count for each harmonic factor. The earlier comparisons use 16 columns. These witnesses use 24, still with degrees 1 through 13. A sum of any number of harmonic squares is nonnegative. The products are accumulated in signed 128-bit integers, including the 24-term dot products, and the same directed bounds and coefficient checks apply. The $9,826$ signed integers in a witness consist of $13\cdot25\cdot24$ factor entries, 25 angle multipliers and $69\cdot29$ spline coefficients at scale $2^{26}$.

## Converting projection error to joint chord distance

Assume now that $P$ has unit rows. Put $B=P^TP$, $m_P=\|B-(25/3)I\|_F$, $Z=(I-H)X$, $s=\|Z\|_F^2$. The orthonormal columns of $PB^{-1/2}$ give the coordinates $Y=B^{-1/2}P^TX$ of the projected part of $X$. Hence $Y^TY=K=X^TX-Z^TZ$. In the range used here
$$
 K\succeq(25/3-.1934-s)I,\qquad B\succeq(25/3-.817m_P)I.
$$
The first estimate uses inertia. The second uses the bound $\sqrt{2/3}$ times the Frobenius norm on the operator norm of a traceless symmetric three-by-three matrix. The trace-free part of $Z^TZ$ has norm at most $\sqrt{2/3}\,s$ since its eigenvalues before centering are nonnegative and sum to $s$.

Use the polar decomposition $Y=O K^{1/2}$. The projected difference for the alignment $PO$ has norm $\|K^{1/2}-(O^T B O)^{1/2}\|_F$. For positive definite $C,D$ the latter type of norm is bounded by $\|C-D\|_F/(\sqrt{\lambda_{\min}(C)}+\sqrt{\lambda_{\min}(D)})$. Indeed, express $C-D=C^{1/2}W+WD^{1/2}$ for $W=C^{1/2}-D^{1/2}$ in left and right eigenbases. Orthogonality of the projection error and separation of the trace in $K-O^T B O$ now give
$$
 \min_{O\in O(3)}\|X-PO\|_F^2\le
 s+\frac{(.274+m_P+.817s)^2+s^2/3}
 {(\sqrt{25/3-.1934-s}+\sqrt{25/3-.817m_P})^2}.
$$
The right side increases with $s$ on the tested interval. The checker verifies positivity and the desired radii by outward ball arithmetic.

## Complete binary covers

For each word the 69 edge intervals start at $[.580,1.175]$. The nonedge floors by graph distance 2, 3, 4 and at least 5 are .925, 1.20, 1.50 and 1.75. Every split cuts an edge interval strictly inside its current endpoints and visits **both closed children**. The root is therefore covered regardless of how the splits were found. At each leaf the reference rows are normalized from the supplied integer triples, and invertibility of $B$ is required.

| Data | Regions | Upper bound on $s_P$ | Upper bound on joint distance |
|---|---:|---:|---:|
| [shell.xz](shell.xz) | 142 | .764 | .911 |
| [fine1.xz](fine1.xz), [fine2.xz](fine2.xz), [fine3.xz](fine3.xz) | 1,779 | .621 | .819 |

Within the second cover the 350 regions on ID 60 give distance below .808, and the 350 on ID 59 give distance below .812. A center in this table is the one associated with the region of the edge lengths. These bounds cannot be used directly as bounds about the candidate.

The decompressed file contains the map IDs and preorder trees, followed by a blank line and the binary data. An internal line gives S, a zero-based edge index and a cut in thousandths. Each L consumes one row of 9,903 signed 32-bit integers. The first two integers give $b$ and the tolerance in millionths. Next come 75 row coordinates at scale $10^9$ and the spline witness. The first row is stored directly and later rows as differences modulo $2^{32}$. Encode signed values by $2a$ for $a\ge0$ and $-2a-1$ otherwise, then concatenate the four byte planes in little-endian order. [The decoder](check.py) checks exhaustion of both streams, coverage of the 19 root words and the maps assigned to each table.
