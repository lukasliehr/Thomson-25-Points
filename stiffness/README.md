# A uniform local reduction to at most 22 search variables

Consider the tangent chart at a tuple of 25 distinct unit vectors $P$,
$$
 x_i(t)=p_i\sqrt{1-\|t_i\|^2}+T_i t_i,\qquad
 R_P^Tt=0,\qquad R_P\omega=(T_i^T(\omega\times p_i))_i .
$$
Each $T_i$ is an orthonormal tangent frame and the last condition fixes rotations. The radius in this result is the Euclidean norm of the **entire** 50-vector $t$. Write $f(t)=E(X(t))$.

**Local theorem.** If the closed ball of radius .0035 on this slice contains a stationary tuple of energy at most 243.812760299, the center Hessian on the slice has at least 25 eigenvalues above 2.3. On any subspace $U$ on which the center Hessian exceeds $2.3I$, the Hessian exceeds $.06I$ throughout the ball under this hypothesis. For each fixed value of the remaining coordinates there is at most one stationary tuple in that fiber. Thus there are at most $47-25=22$ local search coordinates.

At a competitive stationary center itself the radius can be taken to be .007, with 25 directions above .14 throughout. The statements are local. They do not give a single global 22-dimensional parameterization. In particular this count cannot be subtracted from the separate [42-dimensional reduction](../center/OMIT.md).

Run `python -B stiffness/check.py` and `python -B stiffness/modes.py` after the [moment](../tube/MOMENTS.md), [centroid](../metricplus/CENTROID.md), [separation](../marked/README.md) and [reference](../chartplus/README.md) checks. The second test finds a verified subspace of dimension **39** at each of the four rational reference centers. Here only eight local coordinates remain. The earlier energy stopping tests are stronger at those particular centers. The uniform result applies elsewhere as well.

## 1. Half of the real directions have a uniform lower bound

Let $H$ be the Riemannian Hessian of the energy at a competitive stationary tuple. Let $Jv$ rotate each tangent vector by a right angle, with the orientations induced by the sphere. The basic identity is
$$
 H[v,v]+H[Jv,Jv]\ \ge\ \frac12\sum_i V_i\|v_i\|^2,\qquad
 V_i=\sum_{j\ne i}r_{ij}^{-1}.
$$
For a proof take a stereographic coordinate $z$ with pole avoiding the 25 points. Every reciprocal chord is
$$
 g_{ij}=\frac{\sqrt{(1+|z_i|^2)(1+|z_j|^2)}}{2|z_i-z_j|}.
$$
On any complex line in the product chart, the two real second derivatives of $\log|z_i-z_j|$ sum to zero. The corresponding sum for $\frac12\log(1+|z_i|^2)$ is $2|\dot z_i|^2/(1+|z_i|^2)^2=\|v_i\|^2/2$. Exponentiation adds two nonnegative squared first derivatives weighted by $g_{ij}$. Summing gives the inequality, since stationarity identifies the coordinate Hessian of the sum with the intrinsic Hessian.

By the [spectral calculation](../spectral/README.md), $V_i>19.48-1=18.48$. If more than 25 eigenvalues of $H$ were at most 4.62, their span would intersect its image by $J$ nontrivially. A unit vector in the intersection and its right-angle rotation would contradict the displayed inequality. Hence at least 25 eigenvalues exceed 4.62. Infinitesimal rotations lie in the kernel at a stationary point. The positive directions can therefore be taken in the rotation slice.

## 2. Controlling the third derivatives

For each label the following upper bounds hold at a competitive stationary tuple.

| $p$ | 2 | 3 | 4 | 6 | 8 |
|---|---:|---:|---:|---:|---:|
| $S_p=\max_i\sum_{j\ne i}r_{ij}^{-p}$ bounded by | 22 | 27 | 40 | 104 | 300 |

For the $p$th power interpolate $(2-2x)^{-p/2}$ at the endpoints $-1,1-.5838^2/2$ and match values and first derivatives at the three interior nodes with chords 1.17, 1.63 and 1.91. The Hermite error has nonpositive sign since the eighth derivative is positive and the endpoint factors have opposite signs. This gives a degree-seven majorant $q=\sum q_kP_k$. By the [common energy budget](../tube/MOMENTS.md) and the [improved centroid](../metricplus/CENTROID.md),
$$
 S_p\le 25q_0-q(1)+.01645|q_1|
     +\sqrt{.479\sum_{k=2}^7 q_k^2/b_k}.
$$
The [rational script](check.py) verifies the table. The test only uses the sublevel and equilibrium at one point of the box.

Throughout either ball in the theorem the distance in chart parameters to the known or hypothesized stationary point is at most $r=.007$. Let $d=1.000025$. The first, second and third derivatives of the row chart have operator norms bounded by $d,d^3,3rd^5$ respectively, by differentiation of the square root and $d>(1-r^2)^{-1/2}$. Chords can decrease by at most $\sqrt2 r d$ and hence remain above $\kappa=.983$ times their values at that point. Each $S_p$ bound therefore inflates by at most $\kappa^{-p}$.

For $F(z)=1/\|z\|$ write $l=\|z\|$. The first two derivative norms are $l^{-2},2l^{-3}$. For a unit vector $v$ and $c=v\cdot z/l$, the squared norm of $D^3F[v,v,\cdot]$ is $9(1-2c^2+5c^4)/l^8\le36/l^8$. For two unit chart vectors $v,h$, put $a_i=\|v_i\|$, $b_i=\|h_i\|$. The chain rule bounds $|D^3 f[v,v,h]|$ by the sum over unordered pairs of
$$
\begin{aligned}
 &6 d^3 l^{-4}(a_i+a_j)^2(b_i+b_j)\\
 &+2d^4 l^{-3}\big[(a_i^2+a_j^2)(b_i+b_j)+2(a_i b_i+a_j b_j)(a_i+a_j)\big]\\
 &+3r d^5 l^{-2}(a_i^2 b_i+a_j^2 b_j).
\end{aligned}
$$

To see the scalar summations, take $W_{ij}=l_{ij}^{-p}$ off diagonal and zero on the diagonal. Denote the inflated row bounds by $s_p$. For $p=4$, the coefficient of $b_i$ in the first sum without its prefactor is
$$
 a_i^2\sum_j W_{ij}+2a_i(Wa)_i+(W a^2)_i
$$
where $a^2$ is componentwise. With $z=\sum a_i^4$, the norm of this vector is at most $s_p\sqrt z+2\sqrt{s_{2p}(1-z)}+\sqrt{s_{2p}}$. The middle estimate uses $(Wa)_i^2\le s_{2p}(1-a_i^2)$, and the last uses the convex combination of columns with weights $a_i^2$. The result is at most $\sqrt{s_p^2+4s_{2p}}+\sqrt{s_{2p}}$. For each of the two products in the second line use $\sum_jW_{ij}(a_i+a_j)\le\sqrt{s_3^2+s_6}$, by Cauchy–Schwarz, and the analogous bound with $b$. The final contribution without its prefactor is at most $s_2$.

In total the Hessian Lipschitz bound is strictly below
$$
 \frac{6d^3(53+17.321)}{\kappa^4}+
 \frac{6d^4(28.87)}{\kappa^3}+
 \frac{3r d^5\cdot22}{\kappa^2}<640 .
$$
This proves the claim at a stationary center, since $4.62-640(.007)=.14$.

## 3. Centers whose stationarity is unknown

Suppose $X(t_*)$ is stationary at distance at most .0035 in chart coordinates. The full coordinate Hessian at $t_*$ has at least 25 eigenvalues above 4.62 because the chart differential has smallest singular value at least one, and its gradient term vanishes. The rotation kernel there contains the columns of $K\omega=(T_i^T(\omega\times x_i(t_*)))_i$. They differ from $R_P$ in operator norm by less than .004. The singular values of the full rotation map at $X(t_*)$ are the square roots of the eigenvalues of $25I-X^TX$. The earlier inertia bound gives $\sigma_{\min}(R_P)>3.97$ by perturbation of that map and tangency at $P$.

Take a unit vector $v$ in a 25-dimensional positive spectral subspace at $t_*$, so $v\perp K$. Add $w\in\operatorname{im}K$ to make $v+w\perp R_P$. For a unit vector $R_P\omega$ in the center rotation space the distance to $\operatorname{im}K$ is at most $\delta=.004/3.97$, by comparison with $K\omega$. Thus the projection of $v$ onto $\operatorname{im}R_P$ has norm at most $\delta$. The orthogonal projection from $\operatorname{im}R_P$ onto $\operatorname{im}K$ has smallest singular value at least $\sqrt{1-\delta^2}$. Its adjoint, the projection in the opposite direction, has the same singular values since both spaces have dimension three. Consequently one can choose $w$ linearly with
$$
 \|w\|\le\delta/\sqrt{1-\delta^2}<.004/(3.97-.004).
$$
The correction does not change the Hessian quadratic form and is orthogonal to $v$. The quotient on the slice thus exceeds 4.61 on a 25-dimensional subspace.

Going to the center loses at most $640(.0035)=2.24$. This proves the required center test. Moving from the center to any point of the ball loses at most another 2.24, so any certified center subspace above 2.3 has curvature above .06 throughout the ball if it contains a competitive stationary point. The [example check](modes.py) projects untrusted trial columns into the exact slice and verifies positivity of the restricted form by a matrix residual bound. No numerical eigenvalue comparison is trusted.

Fix the coordinates orthogonal to such a subspace $U$ inside the slice. The ball intersects the fiber in a convex set. Strict convexity gives uniqueness of a root of the projected gradient. If a root exists, the residual norm at any trial in the same fiber divided by .06 bounds its distance to the root, by integration along the segment. This is the elimination step. An empty fiber or the absence of a full stationary solution requires its own test.
