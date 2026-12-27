# A further enlargement using direct pair quartics

The [next radial interval](OUTER.md) uses this result to reach
.56588 and .54363 with the same four pair tables.

Let \(X\) be stationary with unordered energy at most that of the rational candidate reference and with the established separation. If some assignment and alignment gives any one of the following joint chord distances or squared projection cutoffs, then \(X\) is in the candidate orbit. The projection implication uses [the stationary inertia bound](../../metricplus/INERTIA.md).

| Label | Joint radius rounded down | Sufficient \(\|J_P X\|_F^2\) | Gram checks | Unresolved boxes |
|---|---:|---:|---:|---:|
| 0, candidate | .53030 | .27177 | 43 | 0 |
| 1, 9050 | .53030 | .27178 | 50 | 0 |
| 429 | .50935 | .25090 | 33 | 0 |
| 6066 | .50935 | .25155 | 13 | 0 |

## Reproduction

Use the [previous eight-shell result](../cover/README.md), including its prerequisites. Then from the repository root on the proof host run both commands.

~~~sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python -B bridge/enlarge/verify.py --jobs 8
python -B bridge/weak/proof.py --jobs 8
~~~

The first verifies the 1,200 four-variable pair comparisons and the symmetry actions. The second reconstructs and proves the full matrix identities, covers the explicit weak coordinates and verifies the four projection cutoffs by Arb. The coefficient files and the normal verifier dependencies suffice. Fitting is optional. The use of a recent polynomial as a search hint can change visit counts with thread scheduling. Each accepted box has its own check.

## Why two different radii appear in one chart

Use the [new direct comparison](../enlarge/README.md). Select the chart by minimizing \(\chi_l/\kappa_l^2\) over all labels, matchings and rotations, with
\[
 K_l=.610,.610,.584,.584,\qquad \kappa_l^2=4\log(1+K_l^2/4).
\]
The four pairs of inner and outer radii **used in the matrix proof** are
\[
 (a_l,R_l)=(.475,.550),(.475,.550),(.456,.527),(.456,.527).
\]
These use the same normalized distance and the same alias halfspaces as the direct pair inequalities. Put
\[
 C=\min_l \frac{4\log(1+(R_l-10^{-5})^2/4)}{\kappa_l^2},\qquad
 r_l=2\sqrt{1-\exp(-C\kappa_l^2/4)}.
\]
The checker uses a downward enclosure of \(C\). If any matching has displacement at most \(r_l\), then its product of 25 cosine factors is at least \(1-r_l^2/4\). Thus the minimum normalized objective is at most \(C\). At the selected chart, the same product gives
\[
 4\log(1+\|z\|^2/4) \le \chi_l < 4\log(1+(R_l-9\cdot10^{-6})^2/4).
\]
The previously proved radii give \(\|z\|>a_l\) for a different orbit. The upper slack covers the restoring rotation error of \(4\cdot10^{-9}\) at each reflected or rotated copy. The old lower endpoint may lose \(5\cdot10^{-9}\) in squared norm there, already covered by the [folding error](../enlarge/README.md#transfer-of-the-polynomials). The argument uses no assumption of symmetry of \(X\).

## A scalar multiplier and a small storage basis

Let \(P\) be the sum of the 300 verified quartic lower bounds including reciprocal reference lengths. Apply the polynomial identity of [the original computation](../../wide/README.md#4-certificates). In addition to its multipliers, one may subtract
\[
 \nu(R_l^2-\|z\|^2),\qquad \nu\ge0.
\]
This replaces the constant by the constant minus \(\nu R_l^2\) and adds \(\nu I\) to the quadratic form. [proof.py](proof.py) makes both changes in ball arithmetic. The multiplier can repair a near-positive Gram proposal by distributing a small positive shift between the linear and quadratic monomial blocks. For instance, adding \(f\nu\|z\|^2\) to the quadratic ball multiplier, with \(0\le f\le1\), changes the two blocks by positive multiples of \((1-f)\nu\|z\|^2\) and \(f\nu\|z\|^4/R_l^2\) after allowing for the constant. When the inner multiplier is positive it can be decreased first. Only the final multipliers and reconstructed matrices are used by the verifier.

The [codec](codec.py) removes one redundant ordering per mixed monomial. For four sorted indices \(a,b,c,d\), the original checker restores the quartic coefficient by averaging the defect over the three possible pairings. Subtracting the same number from the three proposed entries is immaterial to the corrected matrix. We set the \((ab,cd)\) pairing to zero and keep differences on the others. For a cubic the omitted position is \((a,bc)\). This works with repeated indices in the symmetric tensor basis. The free block on purely weak monomials is retained. The nonconstant rows determined by the checker need no independent proposal.

Each record in [the four archives](tables) specifies a byte length, optional earlier record, binary shift, \(\nu\), the inner multiplier and the positive halfspace multipliers. Coefficients and their optional differences have sign-folded integer encodings in eight-bit planes. The large matrix uses the given shift and the radius multiplier matrix uses 29 fractional bits. Decoding only proposes dyadic entries to the verifier. Quantization, choice of a predictor and reconstruction from the omitted orderings need no error assumption. Every proposal undergoes the full 1,176-square identity reconstruction, coefficient lowering, interval Cholesky residual test, and the independent 47-square ball-matrix test.

## Covering the weak coordinates

Use \(t=w/R_l\) and the folded lines from [symmetry.py](../enlarge/symmetry.py), enlarging the offsets **before** combining lines. The input scaling uses a lower binary bound on \(R_l\) in the divisor of the positive offsets. All polynomials in a given cover are valid throughout that cover. [build.py](build.py) specializes the [earlier affine cover](../cover/README.md#cover-by-affine-lower-bounds) with two changes.

1. For a box write \(t=c+h\odot x\), \(|x_i|\le1\). Charge the absolute off-diagonal quadratic, cubic and quartic errors to the **quadratic diagonal**, then take affine lower bounds on that diagonal. This uses
\[
 |x_i x_j|\le(x_i^2+x_j^2)/2,\quad
 |x_i x_j x_k|\le(x_i^2+x_j^2+x_k^2)/3.
\]
The second inequality follows by the arithmetic–geometric mean inequality for the cubes of the absolute values, followed by \(|x_i|^3\le x_i^2\). For the quartic, twice the product of the four \(|h_i x_i|\) factors is at most the sum of the squares of the first and last pair products. In each squared pair use \(x_i^2x_j^2\le(x_i^2+x_j^2)/2\). Symmetry gives precisely the row terms used by the checker.
2. Combine up to twelve affine minorants successively by convex combinations in [order.h](order.h). The choice of weight is heuristic. The program checks it lies in \((0,1)\) before mixing. The resulting lower affine function must still be positive throughout the whole box to exclude it. This adds fewer than 60 binary operations along a path to the [earlier rounding estimate](../cover/README.md#numerical-guard). Even allowing 600 roundings with absolute sum below \(10^5\), the estimated error is below \(7\cdot10^{-9}\), covered by the \(2\cdot10^{-8}\) guard. The single-precision approximation only ranks proposals. No comparison proved positive depends on this approximation.

The diagonal sign test can be applied to the **computed** perturbed
coefficient. On \(|x_i|\le1\), replacing \(d\) by \(d+\delta\)
in \(d x_i^2\) changes the value by at most \(|\delta|\).
For any chosen tangent point \(|u|\le1\) the corresponding affine
expression changes by at most \(3|\delta|\). This is covered by the
factor of three in the guard estimate. No agreement between computed
and exact signs at a nearly vanishing diagonal is required.

The generating code retains both closed children at a split. The full proof forbids the diagnostic early-exit mode, rejects any unresolved box and requires the word `open 0` in the output as well as a successful exit. The four affine thresholds then follow from the same polar comparison as [the preceding radii](../../arcglobal/ENTRY.md#affine-cutoffs). The affine comparison uses the unrounded Arb entry radius. The displayed decimal chord bound and the squared projection cutoff are separate sufficient conditions.
