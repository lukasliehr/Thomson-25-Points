# Thirty-one positive directions from the boost fields

Under the [aggregate assumptions](AGGREGATE.md), the 31st largest eigenvalue of the intrinsic Hessian is strictly above .056. Write $H$ for this Hessian and $l_i$ for the half-trace of its $i$th diagonal block in orthonormal tangent frames. The proof uses the [aggregate comparison](AGGREGATE.md), [pointwise estimates](RADIAL.md), [centroid](../metricplus/CENTROID.md) and [inertia](../metricplus/INERTIA.md). It requires no hull enumeration.

| Number of eigenvalues | Guaranteed strictly above |
|---:|---:|
| 25 | 2.990 |
| 26 | 2.588 |
| 27 | 2.155 |
| 28 | 1.690 |
| 29 | 1.189 |
| 30 | .646 |
| 31 | .056 |

Run `python -B globalplus/spread.py` after the indicated proofs. The [additional record](spread.json) gives a rational estimate on the 25 half-traces, taking 60 univariate Bernstein intervals. All comparisons use exact arithmetic. The eigenvalue bounds are at a stationary tuple. A separate [local propagation](../stiffness/README.md) is necessary to use them at nearby tuples.

## 1. The loss from the diagonal half-traces

Use $L=10.68$, $R=13.971$, $m=(L+R)/2$. We first prove
$$
 \sum_i(l_i-m)^2<22.63. \tag{1}
$$
This uses the scalar counterpart of the [coupled harmonic and residual map](AGGREGATE.md#2-a-linear-map-using-each-chord-residual-once). Again $r$ is a chord, $t=1-r^2/2$, $c=1-r^2/4$, $U=243.8127603$ and $\mu\ge0$. Use $P=\mu/r-g(t)\ge0$ with nonnegative positive-degree Legendre coefficients. As before the joint input consists of $\sqrt{g_k}S_k$ for $k\ge1$ and one $\sqrt{2P}$ per unordered pair. Its squared norm is at most
$$
 D=2\mu U-625 g_0+25g(1).
$$

Write $Q(t)=\sum_{k\ge1}q_k P_k(t)$, where $P_k$ are Legendre polynomials, and define
$$
 b(r)=\frac{2-c}{2r^3}-Q(t)-\frac{m+Q(1)}{24}.
$$
The last numerator includes the polynomial diagonal. For each label,
$$
 l_i-m=\sum_{k\ge1} q_k\Phi_k(x_i)\cdot S_k+
                \sum_{j\ne i} b(r_{ij}).
$$
Thus the linear map giving $l_i-m$ has harmonic row $q_k\Phi_k(x_i)^T/\sqrt{g_k}$ and entries $b/\sqrt{2P}$ at both ends of each residual column. Zero weights with zero numerators use zero entries.

For $d_k\ge0$ with $g_k d_k\ge q_k^2$ put $C(t)=\sum_{k\ge1} d_kP_k(t)$. The harmonic contribution to the map times its transpose is bounded above in semidefinite order by the matrix with entries $C(t_{ij})$. With $v=b^2/P$ and the zero convention, the pair term outside its diagonal in the combined quadratic form is bounded by
$$
 2C(t)x_i' x_j'+\tfrac12 v(x_i'+x_j')^2
 \le\max(-C(t), C(t)+v)\big((x_i')^2+(x_j')^2\big)
$$
in arbitrary real test coordinates.

The record specifies $h,p,a,s$ as in the [directional row estimate](AGGREGATE.md#4-a-directional-majorant-at-each-label), with the order-four term omitted. The checker verifies $h(t)\le a/r$ and
$$
 J(r)=a/r+p(t)-s\ge\max(-C(t),C(t)+v).
$$
To avoid division, it tests $P\ge0$, both $J\pm C\ge0$ and $P(J-C)\ge b^2$ after clearing positive powers of $r$. This forces $b=0$ at any zero of $P$. The harmonic completion on the other 24 points gives an upper bound on the squared operator norm,
$$
 \rho=\sum d_k+aU-276h_0+12\sum_{k\ge1}h_k+
                \sum_{k\ge1}\frac{p_k^2}{2h_k}-24s.
$$
The checker verifies $\rho D<22.63$. In this record `q,d,p` all begin at degree one, `g,h` at degree zero, `z` encodes $s$, and each integer is divided by `scale`.

The loss in $l_i^2\le(L+R)l_i-LR$ is exactly $(R-L)^2/4-(l_i-m)^2$. Inserting (1) into the [42 comparison](AGGREGATE.md#1-the-trace-objective) therefore gives
$$
 \operatorname{tr}(42H-H^2)>
 12972.52+2\left[25(R-L)^2/4-22.63\right].\tag{2}
$$

## 2. Measuring the overlap with conformal boosts

Use the three-column matrix $B$ of boost fields. Its $i$th block maps $v\in\mathbb R^3$ to $\Pi_i v$ in the tangent frame, where $\Pi_i=I-x_i x_i^T$. The inertia bound gives
$$
 \|B\|_{\rm op}^2=\lambda_{\max}(25I-X^TX)<16.87=:\sigma.
$$
At stationarity,
$$
 (HB)_i=\tfrac12\Pi_i(V_i I+N_i)
$$
in those same frames. To see this, differentiate the directional derivative of the energy along a boost. This derivative is $v\cdot g$ with $g=\sum_i V_i x_i/2$. The derivative of the boost field is paired with the vanishing energy gradient. On varying $x_i$ by a tangent vector $u$, differentiating $\sum_{i<j}(x_i+x_j)/(2r_{ij})$ gives
$$
 D_i g[u]=\tfrac12(V_i I+N_i)u+x_i(H_i\cdot u)
$$
where $H_i$ is the single-point energy gradient and vanishes. Taking the transpose gives the claim.

Set $M=\operatorname{tr}(B^THB)$, $T=\|HB\|_F^2$. The tangent compression of $V_i I+N_i$ has half-trace $m_i$ and half-difference $b_i$. By the [pointwise estimates](RADIAL.md) we have
$$
 L_0=24.103<m_i<26.472=R_0,\qquad
 b_i<1,\qquad \|\Pi_i N_i x_i\|<.105.
$$
Since $m_i=3V_i/2-\sum_{j\ne i}r_{ij}/8$, it follows that
$$
 M=\sum_i m_i=3E-\tfrac14\sum_{i<j}r_{ij},\qquad
 T\le \frac{(L_0+R_0)M-25L_0R_0}{2}+25\left(\frac12+\frac{.105^2}{4}\right).\tag{3}
$$
For the latter bound the two tangent eigenvalues contribute $(m_i^2+b_i^2)/2$ to $T$. Use $m_i^2\le(L_0+R_0)m_i-L_0R_0$.

For a lower bound on the sum of chords take $p=.86,\ q=1.73$. Divide $(r-p)^2(r-q)^2(r+2p+2q)$ by its positive coefficient of $r^2$. Write the result as $r^2-A r-B_1 r^3-C r^5+D_0$, where $B_1,D_0>0>C$. Dividing by $r$ and summing gives
$$
 \sum_{i<j}r_{ij}\ge300 A+B_1\sum r_{ij}^2+C\sum r_{ij}^4-D_0 E>413.8.
$$
Indeed, the unordered squared and fourth-power sums are respectively $625-\|\sum x_i\|^2$ and $2(625-2\|\sum x_i\|^2+\|X^TX\|_F^2)$. The latter is below $2(625+625/3+.274^2)$. This proves $M<3U-413.8/4$.

## 3. Weighted trace and eigenvalue count

Choose an orthonormal eigenbasis $u_j$ of $H$, including three rotation directions. Write $\lambda_j$ for the eigenvalues, $\rho_j=\|B^T u_j\|^2/\sigma\in[0,1]$, $f(x)=42x-x^2$ and $b=2/3$. Form
$$
 \begin{aligned}
 P_*&=\sum_j[(1-\rho_j) f(\lambda_j)+\rho_j f((1+b)\lambda_j)]\\
 &=\operatorname{tr}(42H-H^2)+
 \big[42 b M-(2b+b^2)T\big]/\sigma .
 \end{aligned}
$$
Substituting (3) for $T$ in the lower bound makes the coefficient of $M$ negative. Thus the upper bound on $M$ and (2) give $P_*>13270.63$.

We also need the small overlap at low eigenvalues. The pointwise compression and cross-term bounds give
$$
 \|HB-12.5B\|_F^2
 \le\tfrac{25}4\left(2\max(25-L_0,R_0-25)^2+.105^2\right)<28 .
$$
For $0<\tau<12.5$ this implies
$\sum_{\lambda_j\le\tau}\rho_j<28/(\sigma(12.5-\tau)^2)$
by expanding the squared norm in the eigenbasis. The three rotation terms in $P_*$ are zero. Every other contribution is at most $21^2$. For $\lambda_j\le\tau$, use $f(\lambda_j)\le f(\tau)$ and $f((1+b)\lambda_j)-f(\lambda_j)\le42b\tau$. Therefore at most $k-1$ eigenvalues strictly above $\tau$ would imply
$$
 P_*\le(k-1)21^2+(48-k)\tau(42-\tau)
   +\frac{42b\tau\,28}{\sigma(12.5-\tau)^2}.
$$
Each table row gives an upper value strictly below 13270.63, completing the proof.
