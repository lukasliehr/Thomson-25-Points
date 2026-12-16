# Stationarity in a labelled graph bound

Run `python3 -B forces/check.py` from the project directory with Python's standard library and GCC supporting C++20 and signed 128-bit integers. This replays [force.xz](force.xz), 31,004 bytes. The numerical search and its dependencies are optional.

**Conditional result.** If a minimizing configuration admits the triangulation with mixed index 13002487, in the labelling of [the residual list](../run/mixed_left.txt), then

\[
             r_{8,18}>.685,\qquad r_{16,24}>.685 .
\]

This leaves most of the domain of this graph open. The proof uses the [labelled graph inequality](../graphs/README.md), the [distance restrictions](../joint/README.md), the [cofacial bound](../marked/EDGE_BOUND.md) and the [support bound](../fan/README.md).

The excluded region has \(r_{8,18}\le .685\). The checker verifies that this is edge 33 in zero-based lexicographic order, and checks a permutation preserving the cyclic words up to common reversal and rotation of each list, carrying this edge to edge 55. The second restriction follows by relabelling. The permutation need not be a symmetry of the point configuration.

| Test on the first region | Directed bound | Value |
|---|---:|---:|
| Lower bound with stationarity | \(1072300727535722/2^{42}\) | \(>243.812957600\) |
| Upper bound on the same fixed witness's score with stationarity removed | \(1072297063126352/2^{42}\) | \(<243.812124411\) |

The second number concerns the **score of a certificate**, not a configuration's energy. It uses explicit feasible samples for the separate local maximizations. Even computing those maxima perfectly cannot prove exclusion with this particular witness after the force terms are deleted. Other choices of coefficients could perform differently. The first number exceeds the incumbent \(U=243.812760299\).

## Turning equilibrium into univariate functions

For every unordered pair \(e=ij\), put
\[
 a_e=r_e^{-3},\qquad b_e=r_e^{-1},\qquad t_e=x_i\cdot x_j=1-r_e^2/2.
\]
Stack the triples \((a_e,b_e,t_e)\) in a 900-vector \(z\), first the 69 edges and then the 231 nonedges, each group in lexicographic order. The proof data include a real matrix \(W\) of size 25 with diagonal zero. Dot the force equation at each \(i\) with \(\sum_k W_{ik}x_k\). Using \(a_e t_e=a_e-b_e/2\), the **negative** of the resulting sum is

\[
 0=-\sum_{e=ij}(W_{ij}+W_{ji})(b_e-r_e/4)+z^T H z. \tag{1}
\]

The symmetric matrix \(H\) has only the following entries and their transposes. For each ordered triple of distinct indices \(i,j,k\), take \(e=ij,g=ik\) and set
\[
 H_{a_e,t_g}=\tfrac12(W_{ik}-W_{jk}),\qquad
 H_{b_e,t_g}=-\tfrac14 W_{ik}.
\]

Indeed the term with \(k=j\) in the original equation contributes \(W_{ij}a_e(1-t_e^2)=W_{ij}(b_e-r_e/4)\). For distinct indices the coefficient involving \(W_{jk}\) comes from exchanging \(i,j\) in the sum. Two distinct incident pairs have a unique common endpoint, so no matrix entry is accidentally overwritten.

Choose a center \(m\) of length 900 and a symmetric block diagonal matrix \(B\) with one \(3\times3\) block for each pair. Require \(M=B-H\succeq0\). Add \((z-m)^T M(z-m)\) to (1). At stationarity the resulting quantity
\[
 P(z)=-\sum_{e=ij}(W_{ij}+W_{ji})(b_e-r_e/4)
    +z^T Bz-2z^T M m + m^T M m
\]
is nonnegative. It is the sum of 300 **univariate** prices. In the block for \(e\), the constant term is \(m_e^T(Mm)_e\). Reduce the two products \(a_e t_e\) and \(b_e t_e=b_e-r_e/2\) to get the nine functions
\[
 a,\ b,\ t,\ 1,\ a^2,\ ab,\ b^2,\ t^2,\ r.
\]
The original graph proof lower-bounds the corrected energy \(E-P(z)\) by adding these prices to its functions \(g_{ij}\) inside the maxima. Edges contribute half the price in each face, and nonedges contribute their price once. Thus a strict lower bound on \(E-P(z)\) suffices for \(E\).

## Arithmetic and replay

[proof.cpp](proof.cpp) reads the following integers after LZMA decompression. The data are whitespace-separated ASCII.

* The header gives the graph index, cyclic word, edge, upper chord in thousandths and tolerance in millionths. [check.py](check.py) matches the header to the residual word and the stated cut.
* The 625 entries of \(W\) are row-major in units \(2^{-40}\). For each pair follow three entries of \(m_e\) in units \(2^{-32}\) and the six lower triangular entries of \(B_e\), row by row, in units \(2^{-42}\).
* Next come the [adaptive witness](../cells/README.md) coefficients in units \(2^{-22}\), namely 13 by 25 by 16 Gram factors, 25 angle coefficients, and 69 by 5 Delaunay and transfer coefficients.
* Last are 46 triples of sample chords in the order produced by [graph.h](../cells/graph.h) and 231 single sample chords, all in millionths.

Construct \(M\) exactly as an integer matrix \(M_0\) times \(2^{-42}\). A numerical Cholesky computation on \(M-2^{-30}I\) proposes an integer lower triangular \(R\) on scale \(2^{45}\). The proof checks **diagonal dominance with nonnegative diagonal** of
\[
                2^{48} M_0-RR^T
\]
using only signed 128-bit integers. The bounds on entries are \(2^{44}\) for \(M_0\) and \(2^{48}\) for \(R\). A dot product therefore has magnitude at most \(900\cdot2^{96}\) and even the row sums fit. This establishes \(M\succeq0\) independently of floating-point accuracy.

The additional prices are evaluated at segment centers with their derivatives enclosed throughout the segments. `ForcePoly` extends the existing pair evaluator in [enclose.h](../cells/enclose.h). The checker reuses [bounds.h](../cells/bounds.h) with this type substituted for `Poly` in that header only. Its single array of 300 evaluators is constructed in pair order. The arithmetic and cover are those of the [adaptive check](../cells/README.md), including the exact allowance in the final bound. The replay traversed 1,381,292 triangle boxes and 64,039 nonedge intervals.

[sample.h](sample.h) independently checks the last 369 chords against the individual intervals and the circumradius bound for each face. It evaluates the uncorrected scores at those samples using the same directed arithmetic. They lower-bound the local maxima. Since the graph formula subtracts those maxima, this gives an upper bound on the uncorrected score. No consistency across the samples is required for this comparison.

## What was measured on the full graphs

The [pilot](pilot.csv) used three positive scales for the force correction and also refitted the original model at zero scale. All entries here are **sampled** margins relative to 243.8127603, outside the proof.

| Graph | Zero scale | Best positive scale | Best margin |
|---|---:|---:|---:|
| Mixed 13002487 | −.0523264 | .0001 | −.0523062 |
| High 1911 | −.0544068 | .000025 | −.0543586 |
| High 1320 | −.0446424 | .000025 | −.0446395 |
| High 59 | −.0589373 | .00025 | −.0590319 |
| High 60 | −.0580753 | .00025 | −.0579952 |

The best improvement in this sample was about .00008. These data do not establish an optimum for the method. They give little reason to expect this version alone to close the difficult full graphs. A more promising use is to center it within a branch, where the independent local maximizers permit less cancellation of the force residual. The example above tests that use.

The numerical projection of the 900-dimensional moments described below gave a residual norm of 1.128 on the full mixed graph and 3.060 after imposing \(r_{8,18}\le .670\). The estimated first-order gain after paying for the positive matrix bound rose from 1.29 to 9.47 per unit of multiplier scale. These are diagnostics at the current local maximizers. They suggest prioritizing the force test on restricted domains where the fitted residual is large. They do not predict the final certified margins, since the local maximizers change with the scale.

The fitted penalty also identifies where information is lost. For the estimated pair covariance \(C_e\), charge \(\operatorname{tr}(B_e C_e)\) to that pair. The table gives percentages of the total estimated charge in the full-graph pilot, rounded independently.

| Graph | Edges | Distance 2 | Distance 3 | Distance 4 |
|---|---:|---:|---:|---:|
| Mixed 13002487 | 32.61 | 45.70 | 17.10 | 4.59 |
| High 1911 | 38.20 | 39.98 | 18.24 | 3.58 |
| High 1320 | 32.99 | 41.73 | 22.18 | 3.11 |
| High 59 | 37.90 | 40.13 | 18.83 | 3.15 |
| High 60 | 39.95 | 42.12 | 15.67 | 2.27 |

This makes distance-two pairs a useful target for a further test. For a pair opposite a shared edge, one can price the diagonal together with both adjacent triangles, using the opposite signs of their normal coordinates. This could reduce uncertainty in the diagonal that survives even after the five surrounding edge intervals are refined. The percentages describe this fitted penalty only. They are not upper bounds on the gain of a different method.

## Optional discovery

The [search driver](search/generate.py) uses SciPy, NumPy, GCC and the graph optimization code in [cells](../cells/solve.cpp). Run from the project root.

```sh
python3 -B forces/search/generate.py
python3 -B forces/check.py forces/search/proposed.xz
python3 -B forces/search/generate.py --pilot
```

[seeds.xz](search/seeds.xz) stores the five numerical starting points in order 13002487, 1911, 1320, 59, 60. Each is a 5,570-entry little-endian double array in the order of the labelled witness. The solver uses floating arithmetic and the discovery data may depend on the machine. The branch search regenerated the checked payload byte for byte in the development environment.

The first fit records approximate moments of each pair's nine scalar functions by averaging the smooth local maximizations near the end of the run. There is no assumption that these distributions are marginals of a feasible configuration. Let \(S_e\) be a square root of the regularized covariance of \(z_e\). To choose a direction for \(W\), fit cross-covariances with factors \(S_e Q_e\) where the three rows of \(Q_e\) are orthonormal in 12 columns. Minimize the residual of the expected equilibrium equations over these choices. Equivalently, writing \(T\) for the Gram matrix and \(A\) for the symmetric matrix with off-diagonal entries \(a_{ij}\) and diagonal \(\sum_{j\ne i}(b_{ij}/2-a_{ij})\), this targets \(AT=0\). The remaining off-diagonal residual supplies \(W\).

With \(S\) the block diagonal square root, choose \(B\) to make \(\operatorname{tr}(SBS)\) small subject to \(B-H\succeq0\). The auxiliary dual search uses 16-column factors for a correlation matrix with identity diagonal blocks. Pairs with the same sum of label indices modulo 25 are disjoint, hence uncoupled in \(H\) and eligible for simultaneous polar updates. A tentative majorant is rescaled from the largest generalized eigenvalue. Apply a common positive scale to \(W,B\), add a small diagonal allowance for rounding, and verify positivity anew. The branch fit uses edge 33 at upper chord .670 and scale .0001. The proof covers the larger interval ending at .685. Neither the quality of the moment fit nor any solver status enters the certificate.
