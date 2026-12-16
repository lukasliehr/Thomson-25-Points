# A directional centroid bound

Let $x_1,\ldots,x_{25}$ be distinct unit vectors and let $E$ be the sum of their 300 reciprocal chords. Assume stationarity on the sphere and $E\le U=243.8127603$. Then
$$
\left|\sum_i x_i\right|<.01645,\qquad
\left|\frac{1}{25}\sum_i x_i\right|<.000658.
$$
This strengthens the [earlier bound](../tube/MOMENTS.md) of .03 on the sum. There is no graph, inertia or separation hypothesis.

Run `python -B metricplus/centroid.py` from the repository root with the Python standard library. The checker uses polynomial operations from [fan/cover.py](../fan/cover.py). The [directional inertia proof](INERTIA.md) uses the same identities and arithmetic.

## Harmonic notation

Choose any unit vector $u$ as north pole and put $s_i=u\cdot x_i$. Write $\Phi_{\ell m}(x)$ for the real order-$m$ part of the unit degree-$\ell$ spherical harmonic feature. At coordinates $(s,\phi)$, with $\phi$ the azimuth, it is $P_\ell(s)$ for $m=0$ and for $1\le m\le\ell$ it is
$$
\sqrt{\frac{2(\ell-m)!}{(\ell+m)!}}\,
(1-s^2)^{m/2}P_\ell^{(m)}(s)
(\cos m\phi,\sin m\phi).
$$
Here $P_\ell(1)=1$ and the superscript means differentiation. Set missing orders to zero. The spherical harmonic addition formula gives
$\sum_m\Phi_{\ell m}(x)\cdot\Phi_{\ell m}(y)=P_\ell(x\cdot y)$.
The associated Legendre recurrence gives
$$
s\Phi_{\ell m}=A_{\ell m}\Phi_{\ell+1,m}+D_{\ell m}\Phi_{\ell-1,m},
\quad A_{\ell m}=\frac{\sqrt{(\ell+1)^2-m^2}}{2\ell+1},
\quad D_{\ell m}=\frac{\sqrt{\ell^2-m^2}}{2\ell+1}. \tag{1}
$$
Indeed, the differentiated polynomial relation is
$(2\ell+1)sP_\ell^{(m)}
=(\ell+1-m)P_{\ell+1}^{(m)}+(\ell+m)P_{\ell-1}^{(m)}$.
It follows by differentiating the ordinary three-term recurrence and using $P'_{\ell+1}-P'_{\ell-1}=(2\ell+1)P_\ell$. At $\ell=m=0$ use $s=P_1(s)$.

Define
$$
S_{\ell m}=\sum_i\Phi_{\ell m}(x_i),\quad
T_{\ell m}=\sum_i s_i\Phi_{\ell m}(x_i),\quad
V_{\ell m}=\sum_i s_i^2\Phi_{\ell m}(x_i).
$$
Then $T_{\ell m}=A_{\ell m}S_{\ell+1,m}+D_{\ell m}S_{\ell-1,m}$, and the same recurrence applied to $T$ gives $V$. Write $S_\ell,T_\ell,V_\ell$ for the concatenated orders. In particular $S_{00}=25$.

## From stationarity to a lower bound

For an unordered pair write $r=|x_i-x_j|$, $t=1-r^2/2$ and $w=(s_i+s_j)/2$. Stationarity says
$$
\sum_{j\ne i} \frac{x_j-t_{ij}x_i}{r_{ij}^3}=0.
$$
Summing over $i$ and taking the product with $u$ gives $\sum_{i<j} w/r=0$, since $(1-t)/r^3=1/(2r)$.

For the integer coefficients $A,B,G,H$ of [centroid.py](centroid.py), write $g(t)=\sum G_\ell P_\ell(t)$ and $h(t)=\sum H_\ell P_\ell(t)$. The code verifies
$$
R=A-rg(t)>0,\qquad R^2>(1-r^2/4)(B-rh(t))^2
\quad(0\le r\le2).
$$
As $|w|\le\sqrt{1-r^2/4}$, this implies
$(A+Bw)/r>g(t)+wh(t)$ on every actual pair. Summing the inequalities over **ordered** distinct pairs, then adding and subtracting the diagonal on the right, gives
$$
2AE \ge \sum_{\ell=0}^{16}
\big(G_\ell\|S_\ell\|^2+H_\ell S_\ell\cdot T_\ell\big)
-25g(1)-h(1)S_{10}.
$$
By (1), the terms involving $S_{00}$ are $625G_0+25(H_0+H_1/3)S_{10}$. For $\ell\ge1$, the coefficient coupling orders $m$ at degrees $\ell,\ell+1$ is
$$
\sqrt{(\ell+1)^2-m^2}\left(\frac{H_\ell}{2\ell+1}+
\frac{H_{\ell+1}}{2\ell+3}\right).
$$
There is no term at degree 17 because $H_{16}=0$. Its modulus is bounded by the modulus of the $m=0$ coefficient, denoted by $|c_\ell|$. Cauchy–Schwarz bounds the sum of these products below by $-|c_\ell|\|S_\ell\|\|S_{\ell+1}\|$.

The $16\times16$ tridiagonal matrix with diagonal $G_1,\ldots,G_{16}$ and off-diagonal entries $-|c_\ell|/2$ has positive pivots by rational elimination. The remaining quadratic form is therefore nonnegative. Taking $u$ along $\sum_i x_i$ when the sum is nonzero yields
$$
\left(25(H_0+H_1/3)-h(1)\right)\left|\sum_i x_i\right|
\le 2AU-625G_0+25g(1).
$$
The coefficient is positive. Division gives at most $16442450980977421/1000000000001000000<.01645$.

## Exact positivity test

Substitute $r=2z$. For an integer polynomial $\sum_j a_jz^j$ of degree at most $n$, the coefficients in the degree-$n$ Bernstein basis on $[0,1]$ are $\sum_{j\le i} a_j\binom ij/\binom nj$. Multiplication by $n!$ makes them integers. Strictly positive coefficients give strict positivity throughout the interval. Otherwise the checker uses both closed halves with de Casteljau subdivision, keeping sums in place of averages and multiplying the endpoints at depth $j$ by $2^{n-j}$ so both children have a common positive scaling. An unresolved interval is a failure. The two polynomial tests take 20 and 23 terminal intervals. The numerical fit that supplied the integer coefficients plays no role in the proof.
