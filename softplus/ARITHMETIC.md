# Quartic matrices and numerical verification

This gives the proof of [the stationary comparison](README.md#3-comparisons-at-a-center). Numerical fitting and eigensolves only suggest data. Every accepted comparison verifies the actual gradient error, the matrix inequalities, the [tail bounds](SERIES.md) and the residual of a proposed factorization. The station file supplies scalar choices. A full-size matrix need not be stored.

## Polynomial comparison

Put \(M=.6 H+P_*\) in the notation of the main proof. [proof.py](proof.py) verifies
\[
 I\prec W^TW\prec1.00001I,\qquad
 W^T M W\succ\operatorname{diag}(L_i),\quad L_i>.001 .
\]
At the origin \(W=1.000002I\). Elsewhere its columns come from approximate eigenvectors and the same scaling. These checks and the preliminary small-dimensional basis checks use [the Arb matrix routines](../contraction/kernel.py). They test strict row diagonal dominance with positive diagonal after subtracting the product of a proposed numerical factor with its transpose.

Write \(v=Wy\) so \(\|y\|\le\|v\|\le K\). Use \(C(y)\) for the weighted cubic and \(Q(y)\) for the weighted quartic with the error allowances subtracted, as in [the series calculation](SERIES.md). The left side of (2) in the main proof is bounded below by
\[
 \tfrac12\sum L_i y_i^2+C(y)+Q(y).
\]
For \(C=\sum C_{ijk}y_i y_j y_k\) symmetric in its last two indices put
\[
 A_i(y)=\sum_{jk}\frac{L_i^p(C_{ijk}+C_{jik}+C_{kij})}
 {L_i^p+L_j^p+L_k^p}y_j y_k .
\]
Permuting indices gives \(C=\sum y_i A_i(y)\). Use \(\mu_i=L_i\mu_{\rm weak}\) for \(i=0,1\), and \(\mu_i=L_i\mu_{\rm rest}\) for the others. The names refer to the first two slots of the current basis \(W\). The formula works irrespective of their relationship to the original two projection directions. All \(\mu_i\) and \(\gamma_i=.49999L_i-\mu_i\) are positive. The large matrix test proves
\[
 Q-\sum_i A_i^2/(4\mu_i)+K^{-2}\|y\|^2\sum_i\gamma_i y_i^2\ \ge\ 0.
\]
Use \(\mu_i y_i^2+y_i A_i\ge-A_i^2/(4\mu_i)\) and \(\|y\|\le K\). This leaves at least \(.00001\sum L_i y_i^2>9\cdot10^{-9}\|v\|^2\) for \(v\ne0\).

## Matrix construction

The symmetric quadratic basis consists of \((2-\delta_{ij})y_i y_j\), \(i\le j\), in lexicographic order. Its size is \(47\cdot48/2=1,128\). Symmetric bilinear products use half the sum of the two outer products for an off-diagonal coefficient. The inputs per pair in [gram.cpp](gram.cpp) contain eight linear forms, four scalars for the two site and complex normalizations, the central reciprocal chord and three tail constants.

The code `edge` produces four linear-times-quadratic terms for the cubic. In the notation of [the series](SERIES.md#through-degree-four), their sum before weighting is
\[
 -mt+n(m^2/2+P_2)+a(-N_2-C+1.5H-2.5a^2)-bD'.
\]
It also produces seven quadratic products for the quartic and one additional row for the error. The terms in the quartic before weighting are
\[
\begin{aligned}
 &t(nm+am-t/2)+m^2(y/2-n^2/2-m^2/8-an/2-P_2/2)+yP_2\\
 &+C(-C/2-an+3a^2)+D'(-D'/2-bn+3ab)\\
 &+H(.375H-3.75a^2+1.5an)+a^2(4.375a^2-2.5an).
\end{aligned}
\]
The term \(-d_0 y^2\) of the error shares the \(yP_2\) row. Here \(y\) inside the pair formulas denotes the scalar defined in the series calculation, distinct from the 47-vector of the matrix proof.

Append one negative-square product for each \(A_i\). Symmetrize the resulting product matrix. On each four-index term sum the three possible pairings, then give one third of the sum to each pairing. With exactly two occurrences of indices from \(\{0,1\}\), give fraction \(\omega\) of the sum to each pairing separating them and \(1-2\omega\) to the pairing joining them. The fractions sum to one. This preserves the polynomial since expansion in the symmetric basis equals expansion over the four ordered indices, including repeated indices. The positive term is added on the diagonal with entries \(\gamma_i/K^2\) for \(i=j\) and \((\gamma_i+\gamma_j)/(4K^2)\) otherwise.

## Error bounds for the compiled part

The numerical assumptions for this implementation are C++20 with 53-bit IEEE binary64, ordinary nearest rounding and the standard single rounding of `std::fma`. The compiler command disables fast math and implicit contraction. The implementation uses binary64 addition, subtraction and multiplication, with explicit fused multiply-add when available. It checks the floating type, evaluation mode and rounding mode. No optimized external matrix multiplication is used to establish a bound. NumPy's Cholesky result is only a witness. In particular there is no assumption that its pivots or its unverified residual are accurate.

* Every entry supplied by Python is enclosed by an explicit pair of binary64 numbers \(x,e\). Before conversion `encode` uses Arb to check that the original real entry differs from the exact dyadic midpoint \(x\) by less than the supplied exact dyadic radius \(e\). Constant decimal factors in the compiled part are exact dyadics or are padded by \(2^{-50}\).
* For a sum the radius covers both input errors plus rounding of the central sum. For a product of midpoints \(x,y\) with radii \(a,b\), propagate \(a|y|+(|x|+a)b\) plus rounding of the central product. The rounding allowance is \(2^{-50}\) times the absolute rounded midpoint plus \(2^{-950}\). Multiply the nonnegative radius expression by \(1+2^{-44}\) before storing. This dominates the rounding of its at most twelve elementary operations, each with normal relative error at most \(2^{-53}\). The additive padding absorbs underflow. Negation is exact.
* A dot product has \(n\le2500\) terms. The innermost matrix loops advance through these terms in order for each result, with at most \(2n\) elementary roundings. All stored operand midpoints have modulus below \(2^{100}\) and radii below 1. These bounds prevent overflow in the dot products. The scalar assembly checks all factor entries, intermediate product results and output Gram entries for finite bounds. A nonfinite result cannot certify a matrix.
* Denote the computed sums of absolute midpoint entries by \(S_x,S_y\), the maximum absolute midpoint entries by \(M_x,M_y\), and the maximum radii by \(R_x,R_y\). Before final inflation the dot radius is
\[
 S_xR_y+R_xS_y+2500R_xR_y+
 2^{-39}\min(S_x M_y,M_x S_y)+2^{-800}.
\]
The first three terms cover input errors. For midpoint rounding expand the accumulated products of factors \(1+\delta\), \(|\delta|\le2^{-53}\). The excess in absolute value is at most \(5000\cdot2^{-53}/(1-5000\cdot2^{-53})<2^{-39}\) times the sum of absolute products. The minimum displayed bounds that sum with exact absolute column sums. The computed sums themselves take at most 2,500 additions. The code multiplies the radius expression by \(1+2^{-36}\), more than enough for these additions and all scalar roundings in the formula. Even 5,000 underflow errors bounded by \(2^{-1022}\) in a column sum, multiplied by \(2^{100}\), cost less than \(2^{-909}\), within the additive padding.
* Finally compute the interval residual of the accepted Gram matrix minus \(LL^T\), where \(L\) is the numerical Cholesky witness. The same dot product check applies. In each row the midpoint of the diagonal minus its radius must exceed the sum of absolute off-diagonal midpoints plus their radii, inflated by \(1+2^{-36}\) and padded by \(2^{-900}\). There are at most 2,256 additions per row, so this also absorbs rounding of the diagonal subtraction. The exact residual is symmetric. Gershgorin's theorem makes it positive definite, and adding \(LL^T\) preserves the inequality.

The matrix tests are sufficient conditions. A failed trial factor, unresolved interval or failed dominance test aborts the verification.
