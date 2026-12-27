# Larger neighborhoods from quartic bounds in seven weak coordinates

**All eight shells are complete with [the additional comparisons](../bridge/cover/README.md).** The table distinguishes the two outer cases where the original proposals alone left gaps.

| Reference | Shell of \(\|z\|\) | Remainder bounds | Matrix certificates | Cover |
|---:|---|---|---:|---|
| 0, candidate | .3444/1.00001 to .420 | proved | 28 | complete |
| 0 | .420 to .490 | proved, plus seven alternatives | 30 | complete with [reflection and new quartics](../bridge/cover/README.md) |
| 1, saddle 9050 | .3444/1.00001 to .420 | proved | 9 | complete |
| 1 | .420 to .490 | proved | 28 | complete with [the row bound](../bridge/cover/README.md) |
| 429 | .32964/1.00001 to .402 | proved | 2 | complete |
| 429 | .402 to .469 | proved | 16 | complete |
| 6066 | .32964/1.00001 to .402 | proved | 2 | complete |
| 6066 | .402 to .469 | proved | 6 | complete |

The original [cover.cpp](cover.cpp) applies unchanged to six shells. The original quick test on the other two had 41 and 39 unfinished top-level boxes. Their full verification uses [the folded cover](../bridge/cover/cover.cpp).

## Statement

Let \(X\) be 25 distinct unit vectors stationary for the unordered Coulomb energy \(E\), with \(E(X)\le E(P_0)\), where \(P_0\) is the [rational feasible candidate](../local/README.md). Every global minimizer meets these hypotheses. Use the same [four labeled reference tuples](../tube/centers.py) as [the annulus proof](../arcglobal/README.md).

**If any matching and orthogonal transformation puts \(X\) in one of these closed balls, \(X\) belongs to the candidate orbit.** The distance is the Frobenius norm of the entire displacement.

| Reference | Largest \(\|z\|\) | Radius | Radius in [the annulus proof](../arcglobal/README.md) | Cutoff for \(\|J_PX\|_F^2\) | Cutoff there |
|---:|---:|---:|---:|---:|---:|
| Candidate, 0 | .490 | .47592 | .3444 | .21870 | .11355 |
| 9050, label 1 | .490 | .47592 | .3444 | .21870 | .11356 |
| 429 | .469 | .45661 | .32964 | .20045 | .10400 |
| 6066 | .469 | .45661 | .32964 | .20104 | .10449 |

Here \(J_P=I-P(P^TP)^{-1}P^T\). The cutoff follows from the radius by [the polar comparison](../arcglobal/ENTRY.md#affine-cutoffs), repeated in [entry.py](entry.py).

The annulus proof compares the energy with quadratic functions at many centers and keeps two coordinates explicit. Here there is **one center for each reference**, the reference itself, and seven explicit coordinates. Two changes make this possible.

* The remainder of the fourth-order expansion is majorized separately for each of the 300 pairs by a quartic form found by linear programming. For typical low-energy displacements it is about six times smaller than the previous estimate.
* The Gram matrix of the comparison polynomial has a free block on the monomials in the seven explicit coordinates. This proves a **quartic** lower bound in these coordinates, valid for all values of the other forty.

## Verification

~~~sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python -B bridge/cover/check.py --jobs 12
~~~

[The complete driver](../bridge/cover/check.py) runs the remainder bounds, all matrix and cover checks and the polar conversions. The original [check.py](check.py) remains available for individual components. By itself it omits the supplementary comparisons.

## 1. Selecting a chart

Write \(K_l\) for the bounds in the table and \(r_l=K_l/\sqrt{1+K_l^2/4}\) for the new radii. Suppose a contender \(X\) outside the candidate orbit lies in at least one new ball. By the annulus proof every alignment to every reference has distance larger than the previous radius \(r_l'\). As there put
\[
 \chi(P,X)=-4\log\Big(\prod_i\frac{1+p_i\cdot x_i}2\Big),\qquad \kappa_l^2=4\log(1+K_l^2/4),
\]
and minimize \(\chi(P_l,X)/\kappa_l^2\) over all four labels, permutations and orthogonal alignments. A row at distance \(d_i\) contributes the factor \(1-d_i^2/4\), so an alignment at distance at most \(r_l\) has product at least \(1-r_l^2/4=1/(1+K_l^2/4)\) and \(\chi\le\kappa_l^2\). Hence the minimum is attained and at most one. For the selected label write \(P=P_l,\ K=K_l,\ \kappa=\kappa_l\) and \(\chi_0\le\kappa^2\) for the value before normalization.

Use the [stereographic chart and slice](../softplus/README.md#1-a-fixed-stereographic-gauge) \(\tau=Vz\), \(I\prec V^TV\prec1.00001I\). The minimizing orientation enforces the slice. Since \(\chi_0=4\sum_i\log(1+\|\tau_i\|^2/4)\ge4\log(1+\|\tau\|^2/4)\),
\[
 r_l'/1.00001<\|z\|\le\|\tau\|\le K .\tag{1}
\]
Split \(z=(w,s)\in\mathbb R^7\times\mathbb R^{40}\). The first seven columns of \(V\) are close to the seven weakest Hessian modes, but nothing below uses this. The interval in (1) is divided into the shells \(\varrho\le\|z\|\le R\) listed in [chart.py](chart.py).

## 2. Inequalities from other matchings

Let \(Y\) be another transformed and relabeled reference from label \(k\), \(\xi\) its stereographic coordinate about \(P\) and \(m=\max_i|\xi_i|\). The computation of [the annulus proof](../arcglobal/README.md#2-linear-inequalities-from-other-matchings) gives, with \(\chi(Y,X)\ge(\kappa_k^2/\kappa^2)\chi_0\),
\[
 2\langle\xi,\tau\rangle\le\|\xi\|^2+\frac{m^2K^2}{4-mK}+\Big(1-\frac{\kappa_k^2}{\kappa^2}\Big)
 \begin{cases}\kappa^2,&\kappa_k\le\kappa,\\ r_l'^2,&\kappa_k>\kappa.\end{cases}
\]
The two cases use \(\chi_0\le\kappa^2\) and \(\chi_0\ge\sum d_i^2>r_l'^2\). Dividing by twice an upper bound for the norm of the last forty entries of \(V^T\xi\) gives
\[
 a_j\cdot w+n_j\cdot s\le b_j,\qquad\|n_j\|\le1 .\tag{2}
\]
The file [aliases.txt](aliases.txt) lists the copies used. The list need not be complete.

## 3. The comparison polynomial

Let \(F(z)=E(X(Vz))\). A stationary \(X\) has \(DF(z)z=0\), so \(E(X)=\Phi(z)\) with \(\Phi(z)=F(z)-\tfrac15DF(z)z\). In the variable \(\lambda z\) this multiplies the homogeneous term of degree \(j\) by \(1-j/5\) and removes degree five. The terms up to degree four are
\[
 T(z)=F(0)+.8\,DF(0)z+.3\,z^THz+C(z)+Q(z)
\]
with the cubic and quartic of [the series proof](../softplus/SERIES.md#through-degree-four).

**One pair.** For the pair \(i,j\) with reference chord \(r\) put \(b=2\sqrt{1/r^2-1/4}\) and let \(u_i,u_j\in\mathbb C\) be the linear forms of \(z\) used there, so \(|u_i|=\|\tau_i\|/2\). With \(A=b(u_j-u_i)\), \(B=u_iu_j\), \(y=(|u_i|^2+|u_j|^2)/2\) the pair energy is \(\frac1r\sqrt{G/m}\), where
\[
 m=|1+A+B|^2,\qquad G=(1+y)^2-\tfrac14(|u_i|^2-|u_j|^2)^2=1+2y+|u_i|^2|u_j|^2 .
\]
Its chord is \(r\sqrt{m/G}\). By the [separation theorem](../marked/README.md) this exceeds .5838. Write \(\Phi_p,T_p\) for \(\Phi,T\) of the function \(\sqrt{G/m}\) of \(u\in\mathbb C^2\). For each pair and shell the file [majorants.xz](majorants.xz) has twelve coefficients of a quartic form
\[
 \alpha_p=\text{combination of }a^4,\ a^2\beta^2,\ \beta^4,\ a^2c,\ \beta^2c,\ a\beta d,\ a^2y,\ \beta^2y,\ c^2,\ d^2,\ y^2,\ cy,\qquad A=a+i\beta,\ B=c+id .
\]
The program [remainder.cpp](remainder.cpp) proves
\[
 \Phi_p(u)\ge T_p(u)-\alpha_p(u)\quad\text{for }|u|\le\tfrac12(1.00001R),\ \ m/G\ge(.5838/r)^2 .\tag{3}
\]
Since \(\|\tau\|\le1.00001\|z\|\), summing (3) with the factors \(1/r_p\) gives in the shell
\[
 E(X)\ \ge\ \mathcal P(z):=T(z)-\sum_p\alpha_p(u(z))/r_p .\tag{4}
\]

**Proof of (3).** Both sides are invariant under \((u_i,u_j)\mapsto(-u_j,-u_i)\) and under complex conjugation. Put \(u=\lambda\omega\) with maximum norm \(|\omega|_\infty=1\) in \(\mathbb R^4\). By the symmetries three of the eight faces suffice, and it is enough to show
\[
 h(\lambda,\omega)=\alpha_p(\omega)+\lambda^{-4}(\Phi_p-T_p)(\lambda\omega)>0 .
\]
To avoid cancellation for small \(\lambda\), let \(S=1+e_1\lambda+\dots+e_5\lambda^5\) be the Taylor polynomial of \(f=\sqrt{G/m}\) in \(\lambda\). All coefficients of \(G-S^2m\) below degree six vanish, so with the remaining coefficients
\[
 f-S=\frac{\lambda^6 N(\lambda)}{m(f+S)},\qquad N(\lambda)=-\sum_{j\ge6}[S^2m]_j\lambda^{j-6}.
\]
Also \(\Phi_p-T_p=(1-\tfrac15\lambda\partial_\lambda)(f-S)\) because the degree-five term is annihilated. Applying the logarithmic derivative to the quotient gives a formula for \(h\) with an explicit factor \(\lambda^2\). For \(\lambda\ge.07\) the definition is used directly.

The program evaluates \(h\), \(\rho^2-|u|^2\) and \(m-(.5838/r)^2G\) on boxes in \((\lambda,\omega)\) as polynomials of degree three in the four scaled box variables with a bound for the error. Products add the absolute values of all truncated terms. The reciprocal and the square root use their cubic Taylor polynomials with the bounds \(q^4/(1-q)\) and \(.0391\,q^4/(1-q)\) for relative size \(q<.9\). Every operation adds \(10^{-14}\) times the sum of the absolute values of the terms, more than the accumulated rounding error of its at most forty binary64 operations per coefficient, and inflates bounds by \(1+10^{-10}\). A box is finished if a domain function is negative on it, or if \(h\), or \(h\) minus nonnegative multiples of the domain functions, is positive. Otherwise it is bisected. The multipliers may be chosen freely.

## 4. Certificates

Fix a shell. For real \(\mu,\lambda_j\ge0\) and a symmetric positive semidefinite \(\Gamma\), a contender satisfies
\[
 0\ \ge\ \mathcal P(z)-U-10^{-9}-\mu(\|z\|^2-\varrho^2)-\sum_j\lambda_j(b_j-a_j\cdot w-n_j\cdot s)-\Big(1-\frac{\|z\|^2}{R^2}\Big)z^T\Gamma z ,\tag{5}
\]
with \(U=243.812760299\), since every subtracted term is nonnegative and \(E(P_0)<U+10^{-9}\). Let \(e(z)\) be the vector of the 1,176 monomials \(1,z_i,(2-\delta_{ij})z_iz_j\) up to positive scaling. Suppose the right side of (5) equals
\[
 e(z)^TMe(z)+q(w)
\]
with \(M\) positive definite and a quartic polynomial \(q\) in \(w\) alone. Then **every contender in the shell has \(q(w)<0\)**.

The stored \(\mu,\lambda,\Gamma\) and a proposal \(\widetilde M\) are exact binary numbers. [certify.cpp](certify.cpp) restores the identity as in [the earlier matrix proof](../arcglobal/LIFT.md#an-exact-polynomial-identity). The entries of \(M\) for the products \(1\cdot z_i\) and \(z_iz_j\) are forced by the polynomial. For the cubic and quartic blocks the defect of \(\widetilde M\) is averaged over the three positions of each monomial. This is done for all monomials that contain at least one coordinate of \(s\). The entries of \(\widetilde M\) between explicit monomials are left unchanged, and the defect of the monomials in \(w\) alone is \(q\). All coefficients are computed in the [ball arithmetic of the earlier programs](../softplus/ARITHMETIC.md#error-bounds-for-the-compiled-part), including the linear forms, the energy, gradient and Hessian at the reference and the inequalities (2) from Arb. The largest dot products have 2,400 terms, below the checked limit of 2,500. Positive definiteness of \(M\) follows as before from an interval residual with respect to a numerical Cholesky factor and Gershgorin's theorem, that of \(\Gamma\) from Arb. No property of the search for the proposals is used.

## 5. The cover

It remains to show that at every point \(w\) of a shell that can occur one of the polynomials is positive. A contender with first coordinates \(w\) has \(\|s\|\le\sqrt{R^2-\|w\|^2}\). By (2) also \(\|s\|\ge a_j\cdot w-b_j\). The same holds for the sum of two inequalities divided by the norm of the summed normals. [check.py](check.py) adds a selection of such sums.

[cover.cpp](cover.cpp) bisects the cube \(\|w\|_\infty\le R\). It drops a box if it lies outside the ball or if one of these inequalities is violated on all of it. Otherwise the Taylor polynomials of the \(q\) at the center of the box give lower bounds, with the first four derivatives bounded by absolute values except for the sign of the pure second derivatives. A box is finished when one lower bound is positive. Before that a nonnegative multiple of a function that is nonnegative at the points to be covered can be subtracted from \(q\). The program tries \(R^2-\|w\|^2\) near the sphere and \(\sqrt{R^2-\|w\|^2}-(a_j\cdot w-b_j)\) for one \(j\). The second function is concave and is replaced by its tangent plane. The polynomials are lowered beforehand by all errors of their coefficients on the unit ball. A margin of \(10^{-9}\) covers the rounding errors of these evaluations, in which every term passes through fewer than one hundred operations and the sums of absolute values are checked to be below \(10^4\). Any unfinished box causes failure.

This excludes every selected chart for a different orbit. The conclusion at a saddle reference allows the candidate orbit. No symmetry of \(X\), triangulation or combinatorial enumeration is assumed.

## 6. Completing the outer shells

The [supplement](../bridge/cover/README.md) proves the two outer cases using reflected polynomials, Schur complements, a sharper use of the product in Section 1 and seven alternate pair majorants. The labels, distances and cutoffs in the original comparison are unchanged. The searches with `--wide` in [closing/search](../closing/search/search.py) use these cutoffs. The original [local66.xz](local66.xz) serves as the base for a [strict energy exclusion](../bridge/map66/README.md) that works independently of these neighborhoods.

The [original search](search/certificates.py) can still generate new matrix proposals for experiments. Retain the stored archives and their indexing for replay.

**A further step to \(\|z\|\le.525\)** would start from the new radii with its own windows. It would give radius about .508 and cutoffs 2.2 times those of the annulus proof. At 429 a first set of 91 certificates left .007 of the sample points uncovered. At the candidate 87 certificates left .03, mostly at \(\|w\|<.476\) with large \(s\). There a division by the stiff energy \(t=\sum_k m_ks_k^2\) with the Hessian eigenvalues \(m_k\) should help. In tests at \(\|z\|\le.60\) one certificate excluded 96 percent of the sample for \(t\le.4\) and 39 percent for \(t\ge1\).

**What did not help:** four explicit coordinates in place of seven, a much larger weight of the random directions in the linear programs, and the multiple \(\tfrac1{10}\) of the stationarity equation in place of \(\tfrac15\).
