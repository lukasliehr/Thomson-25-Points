# A signed remainder at shifted comparison centers

The definitions and Taylor coefficients through order four are those of [the earlier series proof](../softplus/SERIES.md#through-degree-four). Here the signed calculation also handles the nonzero transverse coordinates of a [comparison center](README.md#3-energy-comparisons-throughout-the-annuli). It uses the actual separation of the trial at the endpoint. There is no separation assumption along an interpolating path.

## Pair variables and bounds

For a fixed pair the energy at \(c+v\), divided by the central pair energy \(\omega\), is
\[
 G f(A+B),\qquad f(Z)=1/|1+Z|,\qquad
 G=\sqrt{(1+n+y)^2-(m+t)^2}.
\]
In this section \(A,B\) denote complex scalars, \(n,m,y,t\) real scalars. In the scaling \(v\mapsto\lambda v\), \(A,n,m\) have weight one and \(B,y,t\) weight two. For clarity write \(r\) for the reference chord, \(b=2\sqrt{1/r^2-1/4}\), and \(\zeta_i,\zeta_j,u_i,u_j\) for the [complex linear forms](../chartplus/README.md#1-stereographic-coordinates) at \(Vc\) and \(Vv\) respectively. Put
\[
 D=1+b(\zeta_j-\zeta_i)+\zeta_i\zeta_j,\qquad
 A=((\zeta_j-b)u_i+(\zeta_i+b)u_j)/D,\qquad B=u_i u_j/D.
\]
With \(d_i=1+\|(Vc)_i\|^2/4\), \(d=\sqrt{d_i d_j}\), \(\omega=d/(r|D|)\), write
\[
 a_i=(Vc)_i\cdot(Vv)_i/(4d_i),\quad s_i=|u_i|^2/d_i,\qquad
 (n,m)=(a_i+a_j,a_i-a_j),\quad
 (y,t)=((s_i+s_j)/2,(s_i-s_j)/2).
\]
Write \(s=\sqrt y\) locally. Then
\[
 |n|,|m|\le\psi s,\quad
 \psi=\sqrt{2((d_i-1)/d_i+(d_j-1)/d_j)},\qquad
 |B|\le c_*s^2,\quad c_*=d/|D|.
\]
These follow by Cauchy–Schwarz and AM–GM. The calculation uses upper bounds \(x_*,S\) for \(|A|,s\), obtained from the two-row matrix of \(A\) and the four-row site block of \(V\). For the latter divide its norm by \(\sqrt8\) since \(d_i,d_j\ge1\). If a weighted norm constraint applies, take the smaller of the ordinary and rescaled operator bounds in [the general tail proof](../softplus/SERIES.md#general-tail-bound). In particular:

* When \(c=0\) and a preceding cone of slope \(M>0\) is used, the positive definite norm matrix has entries \(1-\alpha\) on the first two coordinates and \(1+\alpha m_i/M\) on the rest. The cone gives the squared norm bound \(R^2\).
* At a shifted center, the entries \(1,1,1+\alpha m_2,\ldots,1+\alpha m_{46}\) divided by \(1+\alpha M^2/R^2\) give the squared norm bound \(R^2\) using \(\|v\|\le R,\ \|v_{\rm strong}\|_m\le M\).

The diagonal rescaling uses the inverse square roots of these entries. The original matrix acts on \(v\) in all polynomials.

## Reducing to two scalar variables

Set \(Z=A+B,\ x=|Z|,\ r'=|1+Z|\). Since \(G\ge1/d\) by its product definition and the actual chord exceeds .5838,
\[
 r'\ge .5838\,\omega/d,\qquad x\le x_*+c_* S^2 .
\]
Each row of [sectors.txt](sectors.txt) gives \(X,R_0,a,b_0,h_0,e_0,f_0\) in ten-thousandths. A row is used only if \(r'\ge R_0,\ x\le X\) by the displayed bounds. A floating selection of the row is checked again by intervals.

Write \(f_n\) for the degree-\(n\) homogeneous coefficient of \(f\) at zero, evaluated at \(Z\), and \(p_m=\sum_{n=0}^m f_n\). For \(0\le j\le4\), put
\[
 T_j=\sum_{n=0}^{4-j}\frac{5-j-n}{5} f_n,\qquad
 h=f-Df(Z)[Z]/5=\frac{11(r')^2-1+x^2}{10(r')^3},\qquad
 E_j=T_j-h+j f/5 .
\]
In this notation \(E_j\) denotes a scalar error, distinct from the total energy. On each row [series.py](series.py) verifies
\[
\begin{aligned}
 E_0 &\le a x^4,\\
 \max(0,E_2)+\|D(f-p_4)\|/5 &\le b_0 x^2,\\
 |E_4|/2+\|D(f-p_2)\|/5+1.2x^2 &\le h_0,\\
 |E_1| &\le e_0 x^3,\\
 |E_3|+\|D(f-p_3)\|/5 &\le f_0 x .
\end{aligned}\tag{1}
\]
The derivatives here are real derivatives on \(\mathbb C=\mathbb R^2\).

The rational checks use \(u=(r'-1)/x\in[-1,1]\), \(r'=1+xu\), \(\Re Z=((r')^2-1-x^2)/2\) and \((\Im Z)^2=x^2-(\Re Z)^2\). The first three comparisons, with \(E_2\) in place of its positive part, are the [previous signed polynomials](../softplus/signed.py). The new gradient-only comparison supplies the positive part. For the last two estimates test both signs, clearing \((r')^3\) and cancelling powers of \(x\) exactly. Before squaring any norm inequality, test the sign of its right side. The zero case follows by continuity. The same [tensor Bernstein test](../softplus/SERIES.md#signed-tail-at-the-origin) bisects the box \([0,X]\times[-1,1]\), dropping only cells wholly below \(r'=R_0\). There are 11,416 terminal leaves across all rows and comparisons.

## Subtracting the stationary polynomial

Write \(G_j\) for the weight-\(j\) terms of \(G\). For the stationary expression \(F(c+v)-DF(c+v)v/5\) the exact normalized pair value is
\[
 \sum_{j\ge0}G_j\left[h-j f/5-\tfrac15 Df(Z)[B]\right].
 \tag{2}
\]
Indeed the derivative of \(\lambda A+\lambda^2 B\) at one is \(Z+B\). The series in (2) only expands the numerator. The code checks \(2(\psi S+S^2)<1\), justifying that expansion and termwise differentiation.

For the Taylor polynomial through weight four, first retain the terms
\[
 G_j\frac{5-j-n-k}{5\,k!}D^k f_n(A)[B^k],\qquad j+n+k\le4,
\]
where the superscript \(B^k\) in derivative brackets means \(k\) copies. Substitute \(A=Z-B\) after truncation. For \(j\le4\), the bracket multiplying \(G_j\) becomes
\[
 T_j-\tfrac15 Dp_{4-j}(Z)[B]+P_j.
\]
The higher powers of \(B\) left after collection are
\[
\begin{aligned}
 P_0&=.1 D^2 f_4(Z)[B,B]+.2 f_3(B)-.2 D f_4(B)[Z]+.2 f_4(B),\\
 P_1&=.1 D^2 f_3(Z)[B,B]-.2 f_3(B),\\
 P_2&=.2 f_2(B),\qquad P_3=P_4=0.
\end{aligned}
\]
In particular the polynomial minus (2) has leading terms
\(G_j(E_j+D(f-p_{4-j})(Z)[B]/5)\).
For \(n\le4\) use \(|f_n(Z)|\le x^n\) and bounds \(nx^{n-1}, n(n-1)x^{n-2}\) on first and second directional derivatives for unit directions, as shown by [the integral representation](../softplus/SERIES.md#signed-tail-at-the-origin).

## Explicit error budget

The numerator series is majorized by \(N(s)=2-\sqrt{1-2\psi s-2s^2}\) with nonnegative coefficients. For \(q=\psi\) the coefficients through degree five are
\[
 1,\ q,\ 1+q^2/2,\ L=q+q^3/2,\ W=.5+1.5q^2+.625q^4,\ Z_5=1.5q+2.5q^3+.875q^5 .
\]
In particular \(|G_j|\le [s^j]N\cdot s^j\), and the actual \(G_2=y-m^2/2\) lies in \([0,y]\) since \(q<1\). Write \(c_1=\max(1,c_*)\). Apply (1), grouping \(E_2\) with the gradient term at \(j=0\), \(E_3\) with the gradient at \(j=1\), and \(E_4\) with the gradient at \(j=2\) and the \(D^2f_4\) term. The resulting upper bound for the polynomial minus (2) is
\[
 a x^4+q e_0 x^3s+c_1 b_0 x^2s^2+
 \max(L,qc_1)f_0 x s^3+
 \left[h_0\max(2W,c_1^2)+D_*\right]s^4 .
\]
Here \(D_*\) covers all terms not yet charged. For \(N_{>j}\) the series remainder beyond degree \(j\), all evaluations below are at \(S>0\). With \(Y=S^2\), the code uses
\[
\begin{aligned}
 D_*={}&(.2+.8X)c_1^3Y+.2c_1^4Y^2\\
 &+q S(.6X c_1^2+.2 c_1^3Y)+.2 c_1^2Y\\
 &+.2 L c_1 S(1+R_0^{-2})\\
 &+\frac{.2c_1}{R_0^2}\frac{N_{>3}}{Y}\\
 &+.2\left[\frac{S N_{>5}'-5 N_{>5}}{R_0}
            +\frac{X N_{>4}}{R_0^2}\right]/Y^2 .
\end{aligned}
\]
The first two lines are the remaining terms of \(P_0,P_1,P_2\). The third line uses \(\|D(f-p_1)\|\le1+R_0^{-2}\) at \(j=3\). The fourth charges the gradient term for \(j\ge4\). The last charges \(h-j f/5=(5-j)f/5-Df(Z)[Z]/5\) for \(j\ge5\). After removing \(s^4\), the majorant terms have nonnegative powers and coefficients, so evaluation at the upper bound \(S\) is valid.

Convert odd monomials by \(x^3s\le.15x^4+x^2s^2/.6\) and \(xs^3\le.225x^2s^2+s^4/.9\). Finally with \(z=|A|\), expand \(x\le z+c_1y\) to obtain
\[
\begin{aligned}
 x^4&\le z^4+(4Xc_1+6c_1^2Y)z^2y+(4Xc_1^3Y+c_1^4Y^2)y^2,\\
 x^2y&\le1.1z^2y+11 c_1^2Y y^2 .
\end{aligned}
\]
This gives a quartic \(a'|A|^4+b'|A|^2y+d'y^2\) to subtract, multiplied by \(\omega\). The calculation can also use the [general unsigned majorant](../softplus/SERIES.md#general-tail-bound) whenever its convergence conditions pass. Each choice is justified independently. No accuracy of the heuristic choosing between two valid bounds is required.
