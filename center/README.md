# Three fewer continuous variables by conformal centering

**The remaining search can be conducted in 44 real coordinates.** Modulo orthogonal transformations, a global minimizer is specified by one point in a ball of radius 1.381 in $\mathbb R^{44}$ and a matching of its labels. Three discarded coordinates are recovered by a contraction with factor below .49. The energy-minimizing conformal transformation of the resulting centered tuple is unique and admits a rigorous error estimate. No search over that three-dimensional transformation is necessary.

The dimension count alone would give $2\cdot25-3=47$. The extra step uses the Coulomb interaction. Conformal transformations preserve the faces of the spherical point hull, but they generally change the energy. We minimize that change globally.

The [one-point inverse argument](OMIT.md) gives a separate, smaller parameterization with **42** coordinates. This 44-dimensional chart retains the geometry of the original labels and provides direct Euclidean stopping balls.

## Verification

Run the following after [the moment polynomial](../tube/MOMENTS.md), the [centroid](../metricplus/CENTROID.md) and [inertia](../metricplus/INERTIA.md) calculations, [the common gauge](../focus/GAUGE.md), and the [stereographic comparisons](../chartplus/README.md).

```sh
python -B center/check.py
python -B center/balls.py
python -B center/recover.py
```

The proofs apply to global minimizers. Only the last two scripts need the local comparison results. [check.py](check.py) proves the scalar bounds by rational arithmetic and checks the frame norms by Arb residuals. The 44-coordinate tests are sufficient stopping rules. The full ball has not been covered.

## 1. Optimizing over the conformal orbit

Fix distinct unit vectors $x_i$. For a unit direction $v$ and a real parameter $s$, set $h=\cosh s$, $b=v\sinh s$ and
$$
 D_i=h+b\cdot x_i,\qquad
 T_b(x_i)=\frac{x_i+(1+(b\cdot x_i)/(1+h))b}{D_i}.
$$
This is obtained from the matrix
$$
 B_b=\begin{pmatrix}h&b^T\\ b&I+bb^T/(1+h)\end{pmatrix}
$$
on the null ray $(1,x_i)$. It preserves the form $z_0^2-\|z\|^2$ and has inverse $B_{-b}$. Consequently the new chord is $r_{ij}/\sqrt{D_iD_j}$. The first row $(h,b)$ parametrizes the upper unit hyperboloid. Two future-preserving Lorentz matrices with the same first row differ by a spatial orthogonal transformation on the left. The orbit energy therefore depends only on the first row. A unit-speed hyperbolic geodesic starting from any such row has the form $(\cosh s,v\sinh s)B_b$ after choosing $v$. It suffices to study boosts from an arbitrary starting tuple. Affine planes on the sphere and their half-spaces are given by homogeneous linear inequalities on null rays. The transformation preserves these inequalities with the plane covector transformed by the inverse, since $D_i>0$. Thus the facet incidences, allowed triangulations and flat diagonals persist. Quantitative distance bounds must still be applied to the original minimizing tuple.

Let $F$ denote the unordered energy along a geodesic. At the current tuple write $\alpha_i=v\cdot x_i$ and $V_i=\sum_{j\ne i}1/r_{ij}$. Since $\dot x_i=v-\alpha_i x_i$, differentiation gives
$$
 F'=\tfrac12\sum_i V_i\alpha_i,\qquad
 F''=F-\tfrac14\sum_{i<j}\frac{(\alpha_i-\alpha_j)^2}{r_{ij}}.
$$
This yields an explicit uniform bound
$$
 \boxed{375/2 < F''\le F.}
$$
For the lower bound write $m=\|X^TX-(25/3)I\|_F$. The minorant behind [the moment proof](../tube/MOMENTS.md) holds on all distinct tuples. Keeping its degree-two square gives $F>243.5+.3585m^2$. Order the $\alpha_i$ increasingly. The correction sum without its factor $1/4$ is at most
$$
 \sum_{i<j}|\alpha_i-\alpha_j|=\sum_{i=1}^{25}(2i-26)\alpha_i
 \le\sqrt{5200(25/3+.817m)} .
$$
Here $|\alpha_i-\alpha_j|\le r_{ij}$ and the largest eigenvalue of a traceless symmetric $3\times3$ matrix is at most $\sqrt{2/3}$ times its Frobenius norm. Apply $\sqrt{q}\le(q/238+238)/2$ to the last radicand. The remaining scalar quadratic has strictly positive minimum after subtracting $375/2$.

Integration along rays gives coercivity. Completeness and strict geodesic convexity now give a unique minimum on this orbit, up to spatial orthogonal transformations. At any proposed representative $X'$ put $g=\frac12\sum_i V'_i x'_i$. The hyperbolic distance $\rho$ to the optimal first row and the optimized energy obey
$$
 \rho\le\frac{2\|g\|}{375},\qquad
 F(X')-\frac{\|g\|^2}{375}\le\min F\le F(X').
$$
These follow by integrating the second derivative on the geodesic to the minimizing row. Chord lengths at the minimizer lie between $e^{-\rho}$ and $e^\rho$ times the proposed lengths. These bounds permit interval rejection with an arbitrarily chosen boost, even if its numerical optimization is inaccurate. The inversion is effective to any precision. For example, on the explicit compact ball from the gradient estimate a dense search can make the gradient arbitrarily small. A stationary tuple already minimizes its conformal orbit.

## 2. Exactly centered representative

Apply the same construction to $\Psi=\sum_i\log D_i$. Its first two derivatives along a geodesic are $\sum_i\alpha_i$ and $\sum_i(1-\alpha_i^2)>0$. For a global minimizer at the starting point, the initial absolute derivative is below .01645 and the initial second derivative exceeds $a=25-25/3-.202$ by the new graph-independent comparisons. Under a boost along $v$, $1-\alpha_i(s)^2=(1-\alpha_i(0)^2)/D_i^2$, hence $\Psi''(s)\ge a e^{-2s}$ for $s\ge0$. At $s_*=.001001$ the derivative exceeds
$$
 -.01645+a(1-e^{-2s_*})/2\ \ge\ -.01645+a(s_*-s_*^2)>0 .
$$
Thus the minimum of $\Psi$ is interior to this ball, unique, and characterized by $\sum_i y_i=0$ on the transformed tuple $Y$. Every point moves by at most $s_*$ since the velocity has norm at most one. Since $F'(0)=0$ and $F''\le F$,
$$
 0\le E(Y)-E(X)\le E(X)(\cosh s_*-1)<.000123 .
$$
The comparison follows by integrating $F''-F$ against $\sinh(s-t)$ on $0\le t\le s$. The checker uses the geometric series bound for $\cosh s_*-1$.

## 3. Fixing the rotation and recovering the three centroid coordinates

Use the [common reference](../focus/GAUGE.md) $P$ with the matching appropriate to $X$. Initially $P^TX$ is symmetric positive definite with smallest eigenvalue greater than 7 by the polar comparison there. We have $\|X-P\|_F<1.375$ and $\|x_i-p_i\|<.58$. Before realigning the centered tuple,
$$
 \|P^T(Y-X)\|_F<2.9\cdot5s_*=\epsilon .
$$
Consequently the symmetric part of $P^TY$ exceeds $(7-\epsilon)I$ and the skew part has norm below $\epsilon$. The same orthogonal trace comparison as in the common gauge bounds the realigning change of each row by $2\epsilon/(7-\epsilon)$. Realignment can only improve the total squared distance. In this orientation
$$
 \max_i\|y_i-p_i\|<.586,\qquad\|Y-P\|_F<1.381 .
$$

Write $y_i=p_i\sqrt{1-\|t_i\|^2}+T_i t_i$ in the fixed orthonormal tangent frames. Then $\|t_i\|<.561$, $\|t\|<1.381$, and $R^Tt=0$ with $R$ the infinitesimal rotations of the [reference frame](../contraction/kernel.py). Put $B=[T_1\ \cdots\ T_{25}]$, $H=I-R(R^TR)^{-1}R^T$ and
$$
 D=H B^T(B H B^T)^{-1}.
$$
The code checks $B H B^T\succ16.55 I$, $\|D\|_{\rm op}<.246$ and $\|P\|_{\rm op}<2.9$. Householder reflections give an orthonormal matrix $Z$ of 44 columns spanning $\ker R^T\cap\ker B$. In particular $BD=I$, $R^TD=0$ and $Z^TD=0$.

For $u=Z^Tt$ we have $t=Zu+D b$ with $b=Bt$. Exact centering is equivalent to the fixed point equation
$$
 b=-\sum_i p_i\sqrt{1-\|(Zu+Db)_i\|^2}.
$$
In this formula extend the squared norm inside each radical by capping it at $.561^2$. This extension agrees with every admissible solution. The radial square root is then globally .68-Lipschitz. Therefore the right-hand side is a contraction in $b$ with constant at most $2.9\cdot .68\cdot .246<.49$. It has a unique fixed point for each $u$. If a cap is exceeded at that point, the parameter cannot come from an admissible configuration. The enclosure at a numerical proposal pays for the entire fixed point error by dividing the residual bound by $.51$.

It follows that each minimizing orbit is accounted for by some $u\in\mathbb R^{44}$ of norm below 1.381. A given $u$ yields at most one such orbit. The matching to the original labels is discrete and may be nonunique. There is no assumption that a minimizing orbit must realize any particular triangulation from the residual list.

## 4. Stopping regions

[balls.py](balls.py) uses the [new stationary tests](../chartplus/README.md). For each reference $C$ it verifies a relabeling and orthogonal frame, taking the last column of a proposed orthogonal map from a signed cross product after orthonormalizing the first two. All $p_i\cdot c_i$ are positive. Denote the reference tangent components by $t_0$, the center by $u_0=Z^Tt_0$, the rotation projector by $J=I-H$, and let
$$
 m_0=\max_i\|(t_0)_i\|,\quad
 r_0=\|Jt_0\|,\quad
 e_0=\|\mathbf1^TC\|+\|BJt_0\|.
$$
Suppose $\|u-u_0\|\le r$ and set $w=\|t-t_0\|$. If $M$ bounds both sets of tangent row norms, put $s=M/\sqrt{1-M^2}$. Decomposing $t-t_0$ into its three orthogonal components gives
$$
 w^2\le r^2+r_0^2+\bigl(.246(e_0+2.9s w)\bigr)^2 .
$$
Indeed, the last component is $DBH(t-t_0)$. Subtract the centroid equations and use the radial derivative bound. Starting with $M=.561$, solve this quadratic inequality for the positive root and replace $M$ by the smaller of the previous uniform bound .561 and $m_0+w$. Six passes suffice. The original, uncentered configuration is within $w\sqrt{1+s^2}+.005005$ of $C$ up to an orthogonal transformation.

| Center | Sufficient radius in 44 variables | Conclusion for a global minimizer |
|---|---:|---|
| Candidate | .117 | Candidate orbit |
| 9050 | .121 | Impossible |
| 429 | .163 | Impossible |
| 6066 | .174 | Impossible |

The radius-.062 neighborhood of the segment from the candidate center to 9050 is covered by the first two balls. The radius-.096 neighborhood of the segment from 429 to 6066 is covered by the last two. The proof divides each segment where the endpoint balls have equal squared cross-section radius and applies Pythagoras.

[recover.py](recover.py) provides a second interval route from 44 input intervals to the 300 chord intervals and an energy lower bound, including the error of the proposed minimizing boost. A return value of `None` is inconclusive. The examples on the four centers verify boxes of coordinate half-width $10^{-6}$ by converting the resulting chords back to the [full Gram predicates](../chartplus/BOXES.md). The new chart does not by itself establish global optimality.
