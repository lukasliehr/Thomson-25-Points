# Enforcing common edge lengths with two linear splines

The [earlier reduction](../PROGRESS.md) left 1,038 triangulations. **870 more are excluded on their full domains** by the matrices in the three numbered bundles here. [168 remain at this stage](left.txt). Run `python -B consistency/check.py --jobs 8` from the project directory after the graph reduction. The flag `--tally` only checks the union and skips numerical comparisons.

## Inequality

Use the [labelled harmonic and angular bound](../fast/README.md#the-common-inequality) with $L=13$. Write $t=1-r^2/2$ and let $Z_l=Y_lY_l^T$ be the label Gram matrices. For every unordered pair $ij$ use
$$g_{ij}(r)=\sum_{l=1}^{13}(Z_l)_{ij}P_l(t)-1/r.$$
For a face with corners $i,j,k$, let $r$ be the length of $e=jk$. Let $s_i$ be the signed angle of the [triangle formula](../graphs/README.md#turning-angular-identities-into-a-lower-bound). Use the following term at $i$, and sum cyclically:
$$
\tfrac12g_{jk}(r)+\operatorname{sgn}(j-k)W_e(r)
 +(\lambda_j+\lambda_k+V_e(r))s_i.
$$
Here $j,k$ are read in cyclic face order. The opposite face reads them in reverse order. Thus the two $W_e$ terms sum to zero for the actual shared length. The sum of the two opposite signed angles is nonnegative, so any nonnegative $V_e$ has a nonnegative contribution across the edge. For a known flat diagonal the angle sum is zero and $V_e$ can have either sign. This last option is used **only** by the separate [flat-facet calculation](../flips/README.md).

Let $M_f$ be a rigorous upper bound on the resulting function of three side lengths on face $f$, and $M_{ij}$ an upper bound on $g_{ij}$ for a nonedge. Angular closure and positivity of the harmonic squares give
$$
 E\ge 2\pi\sum_i\lambda_i-\tfrac12\sum_l\operatorname{tr}Z_l
            -\sum_f M_f-\sum_{ij\ \mathrm{nonedge}} M_{ij}.
$$
Every graph has 46 faces and 231 nonedges. Verification uses the same [graph distance bounds](../joint/README.md), $[.58,1.175]$ for edges and the circumradius bound .607. The intervals can be tightened on a branch.

## The new variables

For each edge define $h_l(r)=(1-|20(r-.60)-l|)_+$, $0\le l\le11$. These are the hat functions at .60 through 1.15 in steps of .05, with boundary values zero at .55 and 1.20. Write $z=r-.75$. The two functions are
$$
 V_e(r)=v_0+5v_1(r-.83)_++5v_2(r-1)_++\sum_l b_l h_l(r),\qquad
 W_e(r)=z(u_0+u_1z)+\sum_l c_l h_l(r).
$$
The older two polynomial transfer coefficients are retained. The independent piecewise linear part can penalize a mismatch concentrated in one part of the range. All $v,b$ are nonnegative apart from the explicit flat case. The $u,c$ are unrestricted in sign. Changing the functions changes how much the independent face maxima can overestimate the true sum, with no error term for the signed transfer.

Each leaf has 7,226 signed little-endian 32-bit integers divided by $2^{26}$. These are $13\times25\times16$ factor entries, 25 angle multipliers, then 69 arrays of 29 prices in lexicographic edge order. Each array has the three $v$, twelve $b$, two $u$ and twelve $c$, in that order. The bound routine checks that all coefficients have magnitude at most two.

## Rounding and coverage

[proof.h](proof.h) uses the [directed arithmetic and geometric enclosures](../cells/README.md) with $S=2^{42}$. A factor dot product is accumulated in signed 128-bit arithmetic and the result divided outwards by $2^{10}$ to obtain the interval at scale $S$. The interval for each spline at a midpoint is computed on its affine piece. If midpoint rounding straddles a knot the hull includes both pieces. All slopes of pieces touched by the **entire** chord interval enter the derivative hull. For midpoint $m$ and radius $h$, $V(m)+[-h,h]\,V'([m-h,m+h])$ encloses the values of the pressure. Continuity suffices for the mean-value enclosure when knots are crossed.

The triangle enclosures, Legendre recurrence and one-dimensional nonedge tests are inherited from [the adaptive checker](../cells/bounds.h). The geometry cache stores only geometric data for the common unsplit side domain. Its direct-mapped slots compare the full three dyadic indices before use. Restricted domains bypass that cache. Failure to resolve an interval is never a certificate. Final decisions compare signed integer numerators on scale $2^{42}$ by exact cross multiplication. Float values in logs are for inspection.

After decompression, each numbered bundle starts with the 32-byte SHA-256 digest of the 1,038 source words sorted by ID. The earlier high and mixed namespaces happen to be disjoint **on these two files** and this is checked explicitly. The remaining stream has a decimal record count and lines containing the ID and tolerance in millionths, each followed immediately by the integer array. The checker verifies membership, forbids duplicates within or across the bundles and reconstructs the exact output.

## Discovery

The optional [search](search.cpp), [continuation](continue.cpp) and [inertial fit](inertia.cpp) use sampled maxima, Gram factors and limited-memory quasi-Newton steps. Keeping maximizers from different regions of the triangle, controlling large changes of coefficients and rechecking the best iterate on a finer grid were useful. Some proposals fail. The C++ replay is compiled without fast math and does not call the optimizer. The proof uses only the quantized arrays and the mathematical inputs above.
