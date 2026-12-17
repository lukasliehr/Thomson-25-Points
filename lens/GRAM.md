# Another 253 exclusions from the first harmonic

This step costs one matrix test of order 25 per certificate. It reuses the factors of the [projection bound](UNION.md). It needs no new subdivision and no additional maximization over triangles.

Let $G=XX^T$. On a leaf of the projection comparison, write $Y$ for the **degree-one** factor with 25 rows and 24 columns, $\bar H$ for the averaged projector and $\beta=b/10^5$. Since $P_1(t)=t$, the first harmonic square retained in the [leaf inequality](UNION.md#an-inequality-retained-on-each-open-region) gives
$$
 \langle C,G\rangle<q,\qquad
 C=I-\bar H+\frac{YY^T}{2\beta},\qquad \langle C,G\rangle=\operatorname{tr}(CG).
$$
This inequality holds at a minimizer whether or not it is in the candidate orbit. The upper bound $q$ includes the rounding allowance on $\bar H$.

Each leaf supplies intervals $[l_{ij},h_{ij}]$ for the dot products, computed from the actual edge cuts and graph-distance bounds on the nonedges. Given numbers $d_i$ and $z_{ij}$ for $i<j$, put
$$
 M=C-\operatorname{diag}(d)+Z,\qquad
 Z_{ij}=Z_{ji}=z_{ij}/2\quad(i<j),\quad Z_{ii}=0.
$$
Diagonal entries of $G$ are one. Thus
$$
 \langle C,G\rangle
 \ge \sum_i d_i-\sum_{i<j}\max\{z_{ij}l_{ij},z_{ij}h_{ij}\}+\langle M,G\rangle .
$$

Suppose a matrix $F$ satisfies $M+FF^T\succeq0$. The nonzero eigenvalues of $G$ are those of $X^TX$, so the [stationary inertia theorem](../metricplus/INERTIA.md) gives $0\preceq G\preceq8.536I$. In particular
$$
 \langle M,G\rangle\ge-\langle FF^T,G\rangle\ge -8.536\|F\|_F^2 .
$$
If the resulting lower bound exceeds $q$, the leaf is impossible. The force equations enter this argument through the inertia theorem. A numerical eigendecomposition proposes $F$. It has no accuracy requirement. The [checker](gram.py) forms $FF^T$ itself, verifies strict positivity of $2^{16}(M+FF^T)$ by [the directed residual test](../contraction/kernel.py) and checks the scalar comparison by outward arithmetic.

The [36,268-byte table](gram.xz) contains the leaf key, 25 diagonal integers and pairs giving the zero-based lexicographic unordered-pair index and its signed integer. All coefficients are divided by $10^8$. Omitted pair entries are zero. The [parent checker](union.py) verifies the keys, uses the actual factors and intervals from the tree and checks that every one of these 253 leaves lay beyond the direct local cutoff. No leaf is counted twice.

The coefficients were found by optimizing the displayed lower bound with a smooth approximation to the sum of the negative eigenvalues of $M$. The numerical search examined map 73. Other leaves could admit similar certificates. The [portable proposal code](fit_gram.py) reads its inputs through the [single-leaf driver](leaf.py). See [the worked example](../HANDOFF.md#resume-with-one-region) for a checked refit of one closed leaf. The stored certificates can be checked without SciPy.
