# Shifted jets and a signed remainder

This proves the pair expansions used in [the projected comparisons](README.md). Work at \(z=c+v\), and regard \(v\) as scaled by a formal variable \(\lambda\). For any pair let \(r\) be its reference chord. In [the stereographic determinant formula](../chartplus/README.md#1-stereographic-coordinates) denote the two complex linear forms at \(Vc\) by \(\zeta_i,\zeta_j\), and those at \(Vv\) by \(u_i,u_j\). With \(b=2\sqrt{1/r^2-1/4}\) define
\[
 D=1+b(\zeta_j-\zeta_i)+\zeta_i\zeta_j,\qquad
 A=((\zeta_j-b)u_i+(\zeta_i+b)u_j)/D,\qquad B=u_i u_j/D .
\]
Thus the determinant at \(c+v\) is \(D(1+A+B)\). Write
\[
 d_i=1+\|(Vc)_i\|^2/4,\quad
 a_i=(Vc)_i\cdot(Vv)_i/(4d_i),\quad s_i=|u_i|^2/d_i,
\]
and similarly at \(j\). Set \(n=a_i+a_j,\ m=a_i-a_j,\ y=(s_i+s_j)/2,\ t=(s_i-s_j)/2\). The pair energy divided by its central value \(\sqrt{d_i d_j}/(r|D|)\) is
\[
 G f(A+B),\qquad G=\sqrt{(1+n+y)^2-(m+t)^2},\qquad f(X)=1/|1+X|.
 \tag{1}
\]
Here \(A,n,m\) have weight one and \(B,y,t\) have weight two.

## Through degree four

Write \(A=a+ib,\ B=C+iD'\) for this calculation, using \(b\) now for the imaginary part. Set \(Z=a^2+b^2,\ H=Z+2C\). In order the positive-degree parts of \(G\) through degree four are
\[
 n,\quad N_2=y-m^2/2,\quad N_3=-mt+nm^2/2,\quad
 N_4=-t^2/2+nmt+ym^2/2-n^2m^2/2-m^4/8 .
\]
Those of \(f(A+B)\) are
\[
 -a,\quad P_2=(3a^2-H)/2,\quad P_3=-aC-bD'+3aH/2-5a^3/2,
\]
\[
 P_4=-(C^2+D'^2)/2+3a(aC+bD')+3H^2/8-15a^2H/4+35a^4/8.
\]
These follow by the binomial series in (1). The linear term and twice the quadratic supply the gradient and Hessian in `local` of [proof.py](proof.py). The cubic and quartic used by [gram.cpp](gram.cpp) are
\[
 N_3-aN_2+nP_2+P_3,\qquad N_4-aN_3+N_2P_2+nP_3+P_4 .
\]
Multiply them by the central pair energy and by .4 and .2 respectively. The factors come from \(1-\lambda\partial_\lambda/5\) at \(\lambda=1\), which removes the fifth degree exactly. This is valid for stationary tuples by the [main proof](README.md#3-comparisons-at-a-center).

## General tail bound

Let \(x=|A|\), \(s=\sqrt y\),
\[
 \psi=\sqrt{2((d_i-1)/d_i+(d_j-1)/d_j)},\qquad
 C_*=\sqrt{d_i d_j}/|D|.
\]
Cauchy–Schwarz yields \(|m|,|n|\le\psi s\), and \(|t|\le s^2,\ |B|\le C_*s^2\). A coefficientwise absolute majorant for the series in \(\lambda\) of (1) is
\[
 H(x,s)=\frac{2-\sqrt{1-2Y}}{1-x-C_*s^2},\qquad Y=\psi s+s^2,
\]
evaluated at \(\lambda x,\lambda s\). For the numerator, expand \(G\) as \(1+n+y-\sum_{k\ge1} b_k(m+t)^{2k}(1+n+y)^{1-2k}\) with \(b_k>0\). Taking absolute coefficients gives \(1+Y+\sum b_k Y^{2k}(1-Y)^{1-2k}=2-\sqrt{1-2Y}\). For the reciprocal denominator expand the two conjugate factors to exponent \(-1/2\). The verifier requires \(2Y<1,\ x+C_*s^2<1\) at the upper arguments, justifying termwise differentiation.

For total weight at least six take the nonnegative coefficients of \((x\partial_x+s\partial_s-5)H/5\). For powers \(s^j\) with \(0\le j<4\) factor out \(x^{4-j}s^j\), and from all the rest factor out \(s^4\). Evaluate the five remaining series at upper bounds on \(x,s\). The function `tail` computes this by subtracting lower orders. In detail the first five coefficients of \(2-\sqrt{1-2Y}\) in \(s\) are
\[
 1,\ \psi,\ 1+\psi^2/2,\ \psi+\psi^3/2,\ 1/2+3\psi^2/2+5\psi^4/8 .
\]
With \(u=1/(1-x)\) and these numbers \(g_j\), the first four coefficients of \(H\) are \(g_j u+C_*g_{j-2}u^2\) with absent indices zero. The only lower-order adjustment left for the last group is the \(s^4\) term of \(H\). Use \(x^3s\le x^4/4+x^2s^2\) and \(xs^3\le x^2s^2/4+s^4\). The resulting lower allowance is
\[
 -(a_0 Z^2+b_0 Zy+d_0 y^2)
 \tag{2}
\]
times the central energy, with \(Z=x^2\).

For \(\|v\|\le K\) one may take \(s\le1.00002K/\sqrt8\) by the verified norm of \(V\). If the two-row real representation of \(A\) acting on \(v\) is \(L\), take \(x\le K\|L\|_{\rm op}\). For a diagonal matrix \(D_s\) with \(\|D_s^{-1}v\|\le K\), also take \(x\le K\|L D_s\|_{\rm op}\). Both operator norms are bounded using the exact two-dimensional eigenvalue formula in `a_norm`.

* At zero, if a previous cone gives \(\|s_{\rm strong}\|_m^2\le M\|w\|^2\) in the main notation, take \(D_s^{-2}\) with diagonal \(1-\alpha\) on the first two coordinates and \(1+\alpha m_i/M\) on the rest. The required norm inequality follows from the cone.
* At a shifted center, if \(\|v_{\rm strong}\|_m\le M\), use \(D_s^{-2}\) with diagonal \(1,1,1+\alpha m_2,\ldots,1+\alpha m_{46}\) divided by \(1+\alpha M^2/K^2\).

The diagonal rescaling affects only the tail estimates. All actual polynomials use the original increment.

## Signed tail at the origin

This second bound is used only at \(c=0\) in the larger cones. It exploits the [separation theorem](../marked/README.md) to avoid the large unsigned Taylor remainder in a contracting pair. It bounds exactly the same error as (2), allowing the verifier to choose either proved bound for each pair.

Now \(n=m=0,\ D=d_i=d_j=1\). Put \(X=A+B,\ x=|X|,\ R=|1+X|\), so \(R\ge .5838/r\) by the chord formula and \(G\ge1\). In this section \(x\) refers to \(X\). Write \(B=y b,\ |b|\le1\), choosing \(b=0\) if \(y=0\). Then \(G=(1+2y+|b|^2y^2)^{1/2}=\sum g_j y^j\), with \(g_0=g_1=1,\ g_2=(|b|^2-1)/2\). Let \(f_n\) denote the homogeneous terms of \(f\) at zero, evaluated as polynomials. Define
\[
 h(X)=f(X)-Df(X)X/5=(11R^2-1+x^2)/(10R^3),\quad J=h-.4f .
\]
The exact stationary pair expression divided by the central energy is
\[
 \sum_{j\ge0}g_j y^j (h-.4j f)-\tfrac15\sum_{j\ge0}g_j y^{j+1}Df(X)b .
 \tag{3}
\]
Indeed under radial scaling the derivative of \(A+B\) at one is \(X+B\). The displayed series only expands \(G\).

Subtract the weight-four Taylor polynomial, including all lower terms. To see the cancellations substitute \(A=X-yb\) **after truncation**. The resulting polynomial in \(y\) has coefficients
\[
\begin{aligned}
 T_0&=\sum_{n=0}^4(1-n/5)f_n(X),\\
 T_1&=j(X)-.2\sum_{n=1}^4 Df_n(X)b,\quad
 j=.6 f_0+.4 f_1+.2 f_2,\\
 T_2&=.2g_2-.2(Df_1+Df_2)b+.1 D^2 f_4(X)[b,b],\\
 T_3&=.2 f_3(b)-.2 Df_4(b)X+.2 f_2(b),\qquad T_4=.2 f_4(b).
\end{aligned}
\]
For example, before substitution \(g_\ell y^\ell D^k f_n(A)[b^k] y^k/k!\) is kept precisely for \(n+k+2\ell\le4\), with factor \(1-(n+k+2\ell)/5\). Expansion gives the five expressions above.

For each row of `SHELLS` in [signed.py](signed.py), divide the six integers by 1,000 to obtain \(r_{\max},L,R_0,a,b',d'\). The proof applies when \(r\le r_{\max}\), \(x\le L,\ y\le Y=.011\). The checks \(R_0 r_{\max}\le .5838\) and separation give \(R\ge R_0\). On this domain the checker proves
\[
\begin{aligned}
 T_0-h&\le a x^4,\\
 j-J+.2\|D(f-\sum_{n=0}^4 f_n)\| &\le b' x^2,\\
 .5|h-.8 f-.2|+.2\|D(f-f_1-f_2)\|+1.2x^2&\le d'.
\end{aligned} \tag{4}
\]
The last line uses \(\|D^2f_4(X)[b,b]\|\le12x^2\). More generally \(|f_n(X)|\le x^n\) and the first and second directional derivatives for unit directions are bounded by \(nx^{n-1},n(n-1)x^{n-2}\). For the needed \(n\le4\), expand \(f_n(X)\) as the average of \((-X_1-iX_2\cos\theta)^n\) over a full period, checked by the averages of \(1,\cos^2\theta,\cos^4\theta\) being \(1,1/2,3/8\) and the odd averages zero. Differentiate the integrand and bound both linear factors by the vector norm.

For (4) put \(u=(R-1)/x\in[-1,1]\) when \(x>0\). Then \(R=1+xu,\ X_1=(R^2-1-x^2)/2,\ X_2^2=x^2-X_1^2\). Clear \(R^3\) and cancel the displayed powers of \(x\) where applicable. The routine `polynomials` checks every cancellation exactly. It proves the nonnegative right sides before squaring the two gradient inequalities, testing both signs in the absolute value. The zero case follows by continuity. The rational checker changes to tensor-product Bernstein coefficients on \(0\le x\le L,\ -1\le u\le1\), using \(\binom ij/\binom nj\) for the \(i\)th coefficient of the monomial of degree \(j\) in degree \(n\). Positive coefficients suffice. Otherwise it splits by de Casteljau at the midpoint and tests both closed halves. Only boxes entirely below \(R_0\) can be skipped. This takes 514 terminal intervals across all tests.

For the remaining powers of \(y\), the previous majorant at \(\psi=0\) gives \(|g_j|\le 2^{j-4}\) for \(j\ge3\), since the coefficient at degree three is \(1/2\) and the ratios are less than two. Set \(t_0=1/[2(1-2Y)]\). Using \(|h|\le1/R_0+L/(5R_0^2)\), \(\|Df\|\le1/R_0^2\), the sum for orders \(j\ge3\) in (3) after subtracting \(T_3 y^3+T_4 y^4\) has magnitude at most \(y^3\) times
\[
 \left(\frac1{R_0}+\frac{L}{5R_0^2}\right)t_0
 +\frac{.4}{R_0}\left(3t_0+\frac{Y}{(1-2Y)^2}\right)
 +\frac{.2}{R_0^2}(.5+Yt_0)+.4+.8L+.2Y<5 .
\]
The checker verifies this bound for every row. Together with (4) it suffices to subtract \(a x^4+b'x^2 y+(d'+5Y)y^2\).

Finally put \(z=|A|\) and use the actual upper bound \(y_*\le Y\). The verifier tests \(z_*+y_*<L\). Since \(x\le z+y\), expansion gives
\[
\begin{aligned}
 x^4&\le z^4+(4L+6y_*)z^2y+(4Ly_*+y_*^2)y^2,\\
 x^2y&\le1.1z^2y+11y_* y^2.
\end{aligned}
\]
In the preceding cubic error use \(5 y_*\) in place of \(5Y\). This gives exactly the alternative quartic coefficients in `sharp` of [proof.py](proof.py).
