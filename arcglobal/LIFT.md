# Correcting a Gram proposal without changing its polynomial

This proves comparison (4) in [the annulus proof](README.md#3-energy-comparisons-throughout-the-annuli). The linear, quadratic, cubic and quartic terms are those of [the shifted expansion](SERIES.md). The calculation differs from the earlier square completion by retaining the linear and quadratic monomials together, allowing mixed adjustments and an arbitrary positive definite budget matrix.

## An exact polynomial identity

Let \(H=D^2F(c)\). Write \(C(v)\) for the weighted cubic and \(Q(v)\) for the weighted quartic including the subtracted remainder. With
\[
 B=.3H+P_*/2-10^{-8}I,
\]
it suffices to show \(v^TBv+C(v)+Q(v)\ge0\) for the admitted \(v\). Put \(x=v/R\). Dividing by \(R^2\) gives
\[
 x^TBx+R C(x)+R^2Q(x),\qquad \|x\|\le1.
\]
Use the 1,128-vector \(m(x)\) with entries \((2-\delta_{ij})x_i x_j,\ i\le j<47\). The raw coefficients satisfy \(C(x)=x^T C_0 m(x)\), \(Q(x)=m(x)^T Q_0 m(x)\), with \(Q_0\) symmetric. They are assembled by `polynomials` in [lift.cpp](lift.cpp), reusing [the earlier pair construction](../softplus/ARITHMETIC.md#matrix-construction). Only the pair rows enter, before any negative squares.

For any symmetric positive semidefinite \(\Gamma\), allow the nonnegative difference \((1-\|x\|^2)x^T\Gamma x\). We seek a positive matrix \(A\) of order 1,175 on \((x,m(x))\) representing
\[
 x^T(B-\Gamma)x + R C(x)+ R^2 Q(x) + \|x\|^2 x^T\Gamma x .
 \tag{1}
\]
The top left block is forced. The other two blocks may use any matrices giving the indicated cubic and quartic.

For an array \(T_{i,jk}\), symmetric in \(j,k\), let
\[
 (\mathcal S_3 T)_{i,jk}=(T_{i,jk}+T_{j,ik}+T_{k,ij})/3.
\]
For a symmetric matrix \(T_{ij,kl}\) on unordered pairs put
\[
 (\mathcal S_4 T)_{ij,kl}=(T_{ij,kl}+T_{ik,jl}+T_{il,jk})/3.
\]
Each operator preserves the polynomial represented by its argument. Expanding the factors \(2-\delta_{ij}\) gives a sum over all ordered indices, and each summand in the average is a permutation of this sum. The identity includes repeated indices.

Given arbitrary real proposals \(P\) and symmetric \(D\) for the two remaining blocks, the verifier uses
\[
\begin{aligned}
 A_{11}&=B-\Gamma,\\
 A_{12}&=P+\mathcal S_3(R C_0/2-P),\\
 A_{22}&=D+\mathcal S_4(R^2 Q_0+J-D),\\
 J_{ij,kl}&=(\delta_{ij}\Gamma_{kl}+\Gamma_{ij}\delta_{kl})/2.
\end{aligned}
\]
Here \(A_{21}=A_{12}^T\). The factor \(1/2\) in the cubic compensates the two transposed blocks. Multiplying out gives (1) exactly. Thus verification of \(\Gamma\succ0\) and \(A\succ0\) proves the claimed lower bound, even when the proposed matrices had errors in their polynomial coefficients.

## What is trusted

[verify.py](verify.py) constructs each trial in the original 47-dimensional slice. The first two coordinates come from the row, the remaining 45 from an unverified Newton iteration aiming for \(g_s+\lambda n_j=0\). The old solve is used without the normal for untilted rows. Each numerical coordinate is interpreted as the exact dyadic value passed to Arb. The routine `local` recomputes the energy, gradient and Hessian there using the same differentiation as [the earlier proof](../softplus/proof.py). The weighted diagonal rescaling is used only to estimate the tail.

[fit.py](fit.py) searches for a proposal by alternating affine corrections and positive matrix projections on a rescaled basis. Its convergence, projection formulas, eigensystems and scaling do not enter the proof. Only the exact binary64 matrices delivered at the end of the search are used. The lower triangle determines \(\Gamma\), checked positive by [the Arb residual test](../contraction/kernel.py). The rectangular block and the lower triangle of the quadratic block supply \(P,D\). Both symmetric halves are rebuilt by the verifier.

All the original scalar coefficients, including the actual interval radius, enter [lift.cpp](lift.cpp) through [the checked binary64 conversion](../softplus/ARITHMETIC.md#error-bounds-for-the-compiled-part). The compiled code includes the earlier `Ball` operations, `Lifts::edge` and serial dot products directly from [gram.cpp](../softplus/gram.cpp). The same error argument applies. The largest dot products now have 2,400 terms, below the checked limit of 2,500. Coefficients in the corrections are interval balls as well, including the rounded reciprocal of three. All corrections are computed on the actual intervals. The correction formula itself only requires certified sums and products.

Finally NumPy proposes a Cholesky factor after a small diagonal subtraction. The checker treats its binary64 entries as exact and recomputes the interval residual of \(A-LL^T\). Its diagonal lower endpoints must strictly exceed the respective absolute off-diagonal row sums with the same inflation \(1+2^{-36}\) and padding \(2^{-900}\). Each row has at most 2,350 additions, so the [previous rounding analysis](../softplus/ARITHMETIC.md#error-bounds-for-the-compiled-part) still applies. The exact residual is symmetric. Gershgorin's theorem makes it positive definite, and adding \(LL^T\) preserves the result. The code checks the machine's binary64 format and rounding mode and compiles without fast math. No external linear algebra library is trusted for an inequality.
