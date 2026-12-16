# Pointwise estimates using stationarity about a pole

Take 25 distinct unit vectors stationary for the unordered Coulomb energy, with $E\le U=243.8127603$ and all chords at least .5838. These assumptions hold for a global minimizer by the [feasible upper bound](../local/README.md) and [separation proof](../marked/README.md), which uses the slightly smaller cutoff 243.812760299.

Write $r_{ij}=|x_i-x_j|$, $S_p(i)=\sum_{j\ne i}r_{ij}^{-p}$, $V_i=S_1(i)$, $\Pi_i=I-x_i x_i^T$ and
$$
N_i=\sum_{j\ne i}\frac{(x_i-x_j)(x_i-x_j)^T}{r_{ij}^3}.
$$
The following estimates hold simultaneously at **every label**, independently of the graph and its enumeration.

| Quantity | Strict lower | Strict upper |
|---|---:|---:|
| $V_i$ | 19.14 | 19.917 |
| $S_2(i)$ | | 19.59 |
| $S_3(i)$ | 16.578 | 22.969 |
| $S_4(i)$ | | 31.113 |
| $S_6(i)$ | | 73.773 |
| $S_8(i)$ | | 202.121 |
| Either eigenvalue of the single-point spherical Hessian | 2.015 | 24.859 |
| Trace of that Hessian | | 27.941 |
| Either eigenvalue of the tangent compression of $V_i I+N_i$ | 24.103 | 26.472 |
| Difference between its eigenvalues | | 2 |
| $\|\Pi_i N_i x_i\|$ | | .105 |
| $\|\Pi_i(V_i I+N_i)\|_{\rm op}$ | | 26.473 |

At the same label, at least one other point has chord **below .838** and at least two have chord **below .908**. There are also the following distant neighbors.

| Chord strictly above | 1.630 | 1.688 | 1.752 | 1.818 | 1.903 |
|---|---:|---:|---:|---:|---:|
| Minimum number | 5 | 4 | 3 | 2 | 1 |

Run `python -B metricplus/centroid.py` and `python -B globalplus/radial.py` from the repository root. The [centroid result](../metricplus/CENTROID.md) is only needed for the off-diagonal and full operator norms. The pointwise verifier uses Python integers and rational arithmetic, [polynomial routines](../fan/cover.py) and [22 coefficient records](radial.xz). The numerical proposal method does not enter the proof. The 22 comparisons took about 4.3 seconds on Worldstream.

## Weighted pair comparisons

Choose the marked point as unit north pole $u$. Put $s_i=u\cdot x_i$. For a pair of labels, including possibly the pole, write $r=r_{ij}$, $t=1-r^2/2$, $c=1-r^2/4$, $M=(s_i+s_j)/2$ and $D=(s_i-s_j)/2$. For any $a>0,\alpha,\beta$ use the pair function
$$
f_{ij}=\frac{a+\alpha M+\beta(M^2-cD^2/(1-c))}{r}.
$$
The sum over unordered pairs is exactly $aE$. In fact, summing the stationary equations in direction $u$ gives $\sum M/r=0$. Multiplying the equation at label $i$ by $s_i$ before summing gives zero for the sum of
$$
\frac{2s_i s_j-t(s_i^2+s_j^2)}{r^3}
=\frac{M^2-cD^2/(1-c)}{r}.
$$
The choice of weights does not require the pole to stay fixed under a variation. We use its coordinates as a fixed direction when taking these scalar products.

For the 24 unmarked points we minorize $f_{ij}$ by
$$
K_{ij}=g(t)+h(t)M+j(t)(M^2+D^2)+k(t)(M^2-D^2). \tag{1}
$$
Here $g,h,j,k$ denote Legendre polynomials of degrees at most $n,n-1,n-2,n-1$, with $n=16$ in the records. The symbol $j(t)$ in formulas with a pair of indices means the polynomial. The midpoint and half-difference of the two unit vectors are orthogonal with squared lengths $c,1-c$. Thus $M=\sqrt c\,x$ with $-1\le x\le1$ and $0\le D^2\le(1-c)(1-x^2)$ by Bessel's inequality. For antipodal points use $x=0$.

Set
$$
 A=a-rg,\quad B=c[\beta-r(j+k)],\quad
 C=-\beta c-(1-c)r(j-k),\quad W=c(\alpha-rh)^2.
$$
After multiplication by $r$ the difference is affine in $D^2$. At its two endpoints the expressions have the form
$$
 p+\sqrt c(\alpha-rh)x+q x^2,
 \quad(p,q)=(A,B)\quad\text{or}\quad(A+C,B-C).
$$
The function `pair` verifies $A+B\ge0$, $(A+B)^2\ge W$ for the common endpoints $x=\pm1$ and $p\ge0$ at zero. For each $(p,q)$ it also certifies that at least one of
$$
 -q\ge0,\qquad W-4q^2\ge0,\qquad 4pq-W\ge0
$$
holds throughout each subinterval. A positive quadratic coefficient with its minimum inside $(-1,1)$ needs only the last comparison. This proves (1) on the full domain of the unmarked pairs.

## Harmonic matrices

Use the [real harmonics and multiplication formula](../metricplus/CENTROID.md#harmonic-notation) with this pole. For each fixed order $m$ and each real component, write $S_\ell$ for the sum of the **normalized** features over the 24 unmarked points. Set
$$
 \lambda_{\ell m}^2=\frac{(\ell+m)!}{(2-\mathbf1_{m=0})(\ell-m)!},
 \qquad y_\ell=S_\ell/\lambda_{\ell m}.
$$
Thus the unnormalized feature $(1-s^2)^{m/2}P_\ell^{(m)}(s)\cos(m\phi)$ equals $\lambda_{\ell m}$ times the corresponding normalized one. Here $P_\ell^{(m)}$ denotes differentiation and $\phi$ is azimuth measured from any chosen tangent axis. Use the same convention for the sine component when $m>0$.

Multiplication of a feature by $s$ transforms its sum to $\lambda_{\ell m}(Ty)_\ell$, where
$$
 T_{\ell,\ell+1}=\frac{\ell+1+m}{2\ell+1},\qquad
 T_{\ell,\ell-1}=\frac{\ell-m}{2\ell+1}.
$$
Multiplication by $s^2$ gives $\lambda_{\ell m}(T^2y)_\ell$. Indices run from $m$ to $n$. The omitted upper entry in the last row cannot affect the expressions below because of the degree restrictions. By the addition formula, the ordered sum of (1) **including the diagonal** is the sum over orders and real components of $y^T Z_m y$, where the symmetric matrix is given by
$$
 y^T Z_m y=\sum_{\ell=m}^n\lambda_{\ell m}^2
 [g_\ell y_\ell^2+h_\ell y_\ell(Ty)_\ell+
 j_\ell y_\ell(T^2y)_\ell+k_\ell (Ty)_\ell^2].
$$
Missing polynomial coefficients are zero.

The linear term used in a row is
$$
 L(t,\phi)=\sum_{\ell=1}^n q_\ell P_\ell(t)
 + (1-t^2)^{m_*/2}\cos(m_*\phi)
     \sum_{\ell=m_*}^n d_\ell P_\ell^{(m_*)}(t).
$$
The second term is omitted when $m_*=0$. The off-diagonal estimate uses $m_*=1$, the tangent-direction estimates use $m_*=2$, and the radial estimates use $m_*=0$.

* For order zero, $y_0=24$. Use the matrix on a leading constant 1 and degrees $1,\ldots,n$ obtained from $Z_0$ by putting $2\delta_0$ in its upper left corner and $24(Z_0)_{0\ell}-q_\ell$ in its first row and column off that corner.
* When $m_*>0$, adjoin a leading entry $2\delta_*$ and off-diagonal entries $-\lambda_{\ell m_*}^2 d_\ell$ to $Z_{m_*}$ for the cosine component. The sine component uses just the principal block $Z_{m_*}$.
* For every other order use the unmodified matrix.

`frames` checks strict positive pivots by rational symmetric elimination. Summing the nonnegative forms gives
$$
 \frac12\sum_{i,j\ {\rm unmarked}}K_{ij}
 \ge 288(Z_0)_{00}-\delta_0-\delta_*+\sum_{i\ {\rm unmarked}} L(s_i,\phi_i).
$$
Here $(Z_0)_{00}$ in the constant is the original entry and $\delta_*=0$ when the second shift is absent. The two losses are the entries of `loss` in each record. All coefficient integers, including the pressure parameters in $f_{ij}$, are divided by the record's `scale`.

## Spokes and signed targets

On a spoke from the pole to another point, $t$ is that point's polar coordinate and $f=(a+\alpha c+\beta t c)/r$. Its unmarked endpoint has polynomial diagonal
$$
 K_{ii}=g(1)+h(1)t+[j(1)+k(1)]t^2.
$$
Use the row's signed target $F$ and prove for every spoke
$$
 f-\tfrac12 K_{ii}+L(t,\phi)+F(t,\phi)+J(t,\phi)\ge z . \tag{2}
$$
The additional term $J$ is zero except in the cross-term test below. Then
$$
 \sum F\ \ge\
 288(Z_0)_{00}-\delta_0-\delta_*+24z-aU-\sum J .
$$
This follows by subtracting the polynomial diagonals, adding all 24 spokes, and using $\sum f_{ij}=aE\le aU$ on unordered distinct pairs. For upper bounds the target has a negative sign.

Write $\sigma=\cos(2\phi)$ and $w=(1+\sigma)/2=\cos^2\phi$. With $p$ or $b$ specified by the parameter column of `TARGETS`, the rows use the following functions.

| Row | Signed target $F$ |
|---|---|
| `lower`, `upper` | $r^{-p},-r^{-p}$ |
| `near`, `far` | $\mathbf1_{r<b},\mathbf1_{r>b}$ |
| `min`, `max` | $(3cw-t)/r^3$ and its negative |
| `trace` | $-(1+r^2/4)/r^3$ |
| `floor`, `op` | $(1+cw)/r$ and its negative |
| `ray` | $c\sigma/r$ |
| `tilted` | $-\sqrt c\cos\phi/2$ |

The tangent component of the spoke endpoint in the chosen unit direction is $r\sqrt c\cos\phi$. Differentiating the reciprocal chord along the corresponding unit-speed great circle at the pole gives the single-point Hessian entry $(3cw-t)/r^3$. The two perpendicular directions give the trace. The tangent entry of $V_i I+N_i$ is the sum of $(1+cw)/r$. The sum in `ray` is the entry in the chosen direction minus that in the perpendicular one. Taking the smaller eigenvector as the first axis yields the stated spread bound. Dependence on $\sigma$ is affine in these tests, so both endpoints $-1,1$ suffice.

In `tilted` use
$$
 J=(.365\,r-\mathrm{force}/r^2)\sqrt c\cos\phi .
$$
The term with the record's `force` sums to zero by stationarity at the pole. The first term sums to at most $.365\cdot.01645$ by the centroid bound. Multiply (2) by $r^2$, collect its angular part $\sqrt c\cos\phi$ times a polynomial, and check the remaining part nonnegative with square at least $c$ times that polynomial's square. The signed target sums to the chosen component of $\Pi_i N_i x_i$ since $(x_i-x_j)\cdot x_i=r^2/2$. Reversing the chosen direction bounds its absolute value. Finally the norm of the tangent projection of $V_i I+N_i$ on all inputs is at most $\sqrt{26.472^2+.105^2}<26.473$.

## Exact checks

`radial.py` clears positive powers of $r$ in (2). For each strict threshold the branch with indicator zero includes equality. The charged branch may also be checked at the endpoint without making any assumption there. The final strict comparison to an integer gives a count at least one larger than that integer.

On each rational interval $[l,h]$ substitute $r=l+(h-l)x$ and convert the power coefficients to Bernstein coefficients using
$x^j=\sum_{i=j}^n \binom{i}{j}\binom{n}{j}^{-1} B_i^n(x)$.
The code clears the positive coefficient denominator, the $n$th power of a common denominator of $l,h$, and the factor $n!$. It subdivides by the exact integer rule in the [centroid proof](../metricplus/CENTROID.md#exact-positivity-test). For disjunctions the same closed bisection applies to every polynomial, and an entire interval passes only when one polynomial has all nonnegative Bernstein coefficients. The 22 tests use 4,103 terminal intervals in total. Floating quantities in failure diagnostics never decide a comparison.
