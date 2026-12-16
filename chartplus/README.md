# Four stopping regions in a stereographic chart

Suppose \(X\) consists of 25 distinct unit vectors, is stationary for the Thomson energy, and \(E(X)\le E(P_0)\), with \(P_0\) the [rational feasible candidate](../local/README.md). Every global minimizer satisfies these hypotheses. There is no assumption on separation beyond distinctness, on the hull, on orientation or on symmetry.

Use the [four reference tuples and labels](../tube/centers.py), denoting them by \(P\) as needed. For any matching, take the best orthogonal alignment of \(X\) to \(P\) and put \(d=\|X-P\|_F\). This is the norm of the **whole tuple**, before dividing by five for the RMS displacement. Write \(t_i=T_i^T x_i\) in the reference tangent frames and define
\[
\tau_i=\frac{2t_i}{1+p_i\cdot x_i},\qquad
w=\|W\tau\|_2.
\]
Only the two numbered rows 0 and 1 need \(W\). The matrices in [axis0.txt](axis0.txt) and [axis1.txt](axis1.txt) have two rows and 50 columns, with entries divided by \(10^{10}\).

| Label | Reference | Sufficient without projections | Also sufficient | Conclusion |
|---|---|---:|---|---|
| 0 | Candidate | \(d\le .124\) | \(d\le .200,\ w\le .108\) | Candidate orbit |
| 1 | Saddle 9050 | \(d\le .130\) | \(d\le .203,\ w\le .110\) | Impossible |
| 429 | Saddle 429 | \(d\le .177\) | | Impossible |
| 6066 | Saddle 6066 | \(d\le .197\) | | Impossible |

The [affine tests](LINEAR.md) give an alternative with **one linear combination of dot products** per region, including one for the entire candidate–9050 segment. The [box tests](BOXES.md) cover three tubes in the 300 unordered dot products, of radii .219, .076, and .360. The [69-edge tubes](../reach/README.md) remain useful when most of the other products are unknown.

These are sufficient conditions. Configurations outside the stopping regions remain to be treated. In particular the [common gauge](../focus/GAUGE.md) alone gives a weaker bound on \(d\).

## Replay

Run the [local proof](../local/README.md), then the following from the project root with the usual dependencies.

```bash
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python -B chartplus/check.py --jobs 4
python -B chartplus/linear.py
python -B chartplus/box.py
```

The first command verifies eight quartic matrices, three each on 0 and 1 and one on each other label. It accepts `--label 0`, `--label 1`, `--label 429` or `--label 6066` for a partial replay. The full run takes about 200 CPU seconds on Worldstream. The two other commands each take under two seconds. Only the optional `inertia=True` entry test in `box.py` also requires the [inertia estimate](../rigorous/INERTIA.md).

The computations use [the existing interval kernel](../contraction/kernel.py). NumPy proposes bases, norm bounds and matrix factors. Arb verifies all numerical inequalities, including positive definiteness by strict diagonal dominance with positive diagonal of the interval residual after subtracting the proposed factor times its transpose. No accuracy or optimality of the proposals is assumed.

## 1. Stereographic coordinates

Write \(a_i=\|\tau_i\|^2/4\). In the stated neighborhoods
\[
 x_i=\frac{(1-a_i)p_i+T_i\tau_i}{1+a_i},
 \quad t_i=\frac{\tau_i}{1+a_i},\qquad
 d^2\le\|\tau\|^2\le\frac{d^2}{1-d^2/4}.
\]
Indeed \(\|\tau_i\|^2=d_i^2/(1-d_i^2/4)\) for \(d_i=\|x_i-p_i\|\). Use the [rotation matrix](../local/README.md#center-and-gauge) \(R\). Optimal alignment gives \(R^Tt=0\). At a step with \(\|\tau\|\le K\), the checked bound \(\|R\|^2<17\) gives
\[
 \|R^T\tau\|^2\le17\|\tau-t\|^2
 \le\frac{17K^2}{16}\sum_i\|\tau_i\|^4. \tag{1}
\]

Here is the main simplification of the pair expansion. For \(i,j\), set \(c=p_i\cdot p_j,\ r=\sqrt{2-2c},\ v=(p_i\times p_j)/\sqrt{1-c^2}\). Resolve \(T_i\tau_i/2\) in the orthonormal pair \(v\times p_i,v\) and form the complex number \(\zeta_i\) from its two coordinates. Use the same rule with \(p_j\). Then
\[
 \frac{r}{\|x_i-x_j\|}
 =\frac{\sqrt{(1+a_i)(1+a_j)}}{|1+A+B|},\quad
 A=2\sqrt{r^{-2}-1/4}\,(\zeta_j-\zeta_i),\quad B=\zeta_i\zeta_j.
 \tag{2}
\]
To verify, use \(p_i=(0,0,1)\), \(p_j=(\sin\theta,0,\cos\theta)\), \(v=(0,1,0)\), square both sides and substitute the stereographic formula. Equivalently, the unnormalized complex columns of the two sphere points are \((1,\zeta_i)^T\) and
\((\cos(\theta/2)-\sin(\theta/2)\zeta_j,\sin(\theta/2)+\cos(\theta/2)\zeta_j)^T\).
The squared modulus of their determinant, divided by their squared norms, equals \(\|x_i-x_j\|^2/4\) by multiplication. Dividing the determinant by \(r/2\) gives \(1+A+B\). The verifier requires the denominators and square roots used for each frame to exist.

## 2. A majorant for the stationary remainder

Give \(A\) weight one, \(B,a_i,a_j\) weight two. Set \(u=(a_i+a_j)/2\), so \(|B|\le u\). A coefficientwise majorant for (2) along \(\tau\mapsto\lambda\tau\) is the power series
\[
 H(x,y)=\frac{2-\sqrt{1-2y}}{1-x-y},\qquad
 x=\lambda |A|,\quad y=\lambda^2u .
\]
For the denominator expand both conjugate factors to exponent \(-1/2\) and use absolute values. For the numerator put \(z=(a_i-a_j)/2\). Expand \(\sqrt{(1+u)^2-z^2}\) as \(1+u-\sum_{k\ge1} b_k z^{2k}(1+u)^{1-2k}\) with \(b_k>0\). Taking absolute coefficients and using \(|z|\le u\) gives at most \(1+u+\sum b_k u^{2k}(1-u)^{1-2k}=2-\sqrt{1-2u}\).

For the stereographic energy \(F\), stationarity makes \(F(\tau)-DF(\tau)\tau/5=F(\tau)\). The homogeneous factors are \(1-n/5\) in degree \(n\), so degree five vanishes. For the tail use the positive coefficients of \((x\partial_x+2y\partial_y-5)H/5\) of weight at least six. Split into terms with zero, one, or at least two powers of \(y\). Factor out \(x^4,x^2y,y^2\) respectively. The remaining series have nonnegative coefficients. Evaluate them at interval upper bounds \(x_*,y_*\) for \(|A|,u\), checking \(x_*+y_*<1,\ 2y_*<1\). These strict inequalities also justify differentiation. The resulting three numbers \(a,b,d'\) give a lower error allowance of
\[
 -\frac{a |A|^4+b |A|^2u+d'u^2}{r}
\]
per pair. The routine `majorant` implements the series by subtraction. Specifically, with \(m=1/(1-x)\), the zero and one parts of \(H\) are \(m,y(m+m^2)\). The weight-four term of the part with at least two powers of \(y\) is \(5y^2/2\).

## 3. Quadratic, cubic and quartic terms

Let \(g,H_0\) be the tangent gradient and Hessian at zero, common to the stereographic and [tangent-projection charts](../local/README.md). The interval tests in `derivative` establish \(\|g\|<10^{-18}\) for 0 and \(<10^{-9}\) otherwise, and
\[
 I\prec V^T V\prec1.00001I,\qquad
 V^T(H_0+RR^T)V\succ\operatorname{diag}(L_i).
\]
Write \(\tau=Vz\), so \(\|z\|\le K\). Usually the majorant uses \(\tau=Vy,\ \|y\|\le K\). The last passes at labels 0 and 1 instead use the smaller set described in `5. In either case `rows` bounds \(|A|\) and \(u\) by the operator norms of the two-row real representation of \(A\) and of the two stacked site blocks, the latter squared and divided by eight. The factors \(K\) and \(K^2\) are included.

For clarity, let \(s_i=\|\tau_i\|^2,\ U_i=T_i\tau_i,\ v_i=U_i\cdot p_j,\ v_j=U_j\cdot p_i,\ l=v_i+v_j,\ Z=U_i\cdot U_j-c(s_i+s_j)/2\). In the tangent-projection chart the dot increment through degree four is
\[
 l+Z-(v_i s_j+v_j s_i)/2-c(s_i-s_j)^2/8 .
\]
Expanding \((r^2-2\delta)^{-1/2}\) gives coefficients \(r^{-3},3/(2r^5),5/(2r^7),35/(8r^9)\) for \(\delta\) through \(\delta^4\). To convert the summed cubic and quartic to stereographic coordinates add respectively
\[
 -\tfrac14\sum_i s_i g_i\cdot\tau_i,\qquad
 -\tfrac14\sum_i s_i (H_0\tau)_i\cdot\tau_i
\]
from the cubic term in \(t_i=\tau_i/(1+a_i)\). The routine `rows` multiplies these jets by .4 and .2 respectively. Write \(C\) for the resulting cubic and \(Q\) for the resulting quartic after subtracting all the tail allowances and \(.3(17K^2/16)\sum_i s_i^2\) from (1). Thus
\[
 E(X)-E(P)-.8g\cdot\tau\ \ge\
 .3\sum_i L_i z_i^2 + C(z)+Q(z).
\]

## 4. Checking the quartic inequality

A step specifies \(\nu\ge0\), coefficients \(p_i\) for \(\mathcal P(z)=\sum p_i z_i^2\), and credit \(b\) equal to \(0,.000212,.001880,.005210\) on the four labels respectively. Put
\[
 M_i=.6 L_i+b/K^2+\nu p_i.
\]
All \(M_i>.002\). For \(C=\sum_{ijk}C_{ijk}z_i z_j z_k\), symmetric in the last two indices, split \(C=\sum_i z_i A_i(z)\) by setting
\[
 A_i(z)=\sum_{jk}\frac{M_i^{e}(C_{ijk}+C_{jik}+C_{kij})}
 {M_i^{e}+M_j^{e}+M_k^{e}} z_j z_k .
\]
The split follows by permuting the summed indices. The positive exponent \(e\) is allowed to vary to redistribute the cubic between the weak and strong modes. The square budgets \(\mu_i/M_i\) have one value on the first two coordinates and one on the remaining 48. With \(\gamma_i=.49999M_i-\mu_i>0\), `square` verifies
\[
 Q(z)-\sum_i\frac{A_i(z)^2}{4\mu_i}
  +\frac{\|z\|^2}{K^2}\sum_i\gamma_i z_i^2 \ge 0.
\]
As in [the earlier Gram test](../tube/README.md#the-interval-matrix-proof-of-4), use the basis \((2-\delta_{ij})z_i z_j\) for \(i\le j\). Sum the symmetric Gram entries of the three pairings of four indices and divide by three. With exactly two weak indices, the two pairings that separate them instead each receive fraction \(w_*\), and the pairing joining them receives \(1-2w_*\). The fractions sum to one, so the quartic is unchanged, also for repeated indices. Add the last term as a diagonal matrix. All choices of \(e,\mu_i/M_i,w_*\) are explicit in `STEPS` in [check.py](check.py).

Complete the squares using \(\mu_i z_i^2+z_i A_i\ge-A_i^2/(4\mu_i)\). Since \(\|z\|\le K\), the result is
\[
 E(X)-E(P)-.8g\cdot\tau+b/2+\nu\mathcal P(z)/2
 \ \ge\ .00001\sum_i M_i z_i^2. \tag{3}
\]

## 5. Contraction to the final pass

On the three saddle labels the test checks \(E(P)-b/2-10^{-9}>243.812760299\). For label 0, \(d\le10^{-6}\) already gives the candidate orbit by local uniqueness. Otherwise \(\|\tau\|>10^{-6}\) and the right side of (3) dominates the gradient error strictly. Hence, assuming a contender outside the candidate orbit on 0, or any contender on the other three labels, every step with \(\nu>0\) forces \(\mathcal P(z)>0\). A pass with \(\nu=0\) gives the final contradiction.

The two longer runs have \(z_w=(z_0,z_1)\). Their steps use

| Label | First \(K\) and forced inequality | Second \(K\) and forced inequality | Last \(K\) |
|---|---|---|---:|
| 0 | .202, \(\sum_{i\ge2}z_i^2<\|z_w\|^2\) | .154, \(\sum_{i\ge2}L_i z_i^2<.22\|z_w\|^2\) | .125 |
| 1 | .205, \(\sum_{i\ge2}z_i^2<1.10\|z_w\|^2\) | .160, \(\sum_{i\ge2}L_i z_i^2<.25\|z_w\|^2\) | .131 |

For the smaller balls in the theorem the direct stereographic bound meets every \(K\). For the larger regions use the projection cap after the first two passes. The first two columns of \(WV\) have least singular value above one and the other 48 together have Frobenius norm below \(10^{-7}\). Thus \(\|z_w\|\le w+10^{-7}\). If the forced inequality is \(\sum_{i\ge2}m_i z_i^2<\rho\|z_w\|^2\), the next step checks
\[
 \|\tau\|^2\le1.00001(1+\rho/\min_{i\ge2} m_i)(w+10^{-7})^2<K_{\rm next}^2
\]
with the stated cap for \(w\). On the last pass use \(\tau=V\operatorname{diag}(1-1.4p_i)^{-1/2}y\) **only for the tail bounds**, with \(p_i=\rho\) on the first two coordinates and \(-L_i\) otherwise. Indeed \(\|y\|^2=\|z\|^2-1.4\mathcal P(z)\le K^2\) by the preceding pass. Labels 429 and 6066 use single steps at \(K=.178\) and .198.
