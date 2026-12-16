# A uniform lower bound on conformal curvature

For every tuple of **25 distinct unit vectors**, along every unit-speed hyperbolic geodesic of the [conformal orbit](../center/README.md),
$$
 F''>\frac{115257354563197}{562500000000}>204.9 .
$$
No separation, stationarity or energy bound is assumed. The proof uses one set of degree-13 coefficients. Run `python -B globalplus/curvature.py` with the Python standard library. The checker uses 63 Bernstein intervals and 105 positive pivots.

Let $s_i$ be the coordinate along the unit boost axis at the current tuple. For each pair set $r=|x_i-x_j|$, $t=1-r^2/2$, $c=1-r^2/4$, $M=(s_i+s_j)/2$ and $D=(s_i-s_j)/2$. The conformal second derivative is
$$
 F''=\sum_{i<j}(1-D^2)/r.
$$
Write $G,J,K$ for the three Legendre polynomials with integer coefficients in [curvature.py](curvature.py) and $S=10^{12}$. We verify
$$
 S(1-D^2)>r\left[G(t)+J(t)(M^2+D^2)+K(t)(M^2-D^2)\right].
$$
The midpoint and half-difference are orthogonal with squared lengths $c,1-c$. Their squared projections $M^2,D^2$ lie in the triangle with vertices $(0,0),(c,0),(0,1-c)$ by Bessel's inequality. This includes antipodal points. Both sides are affine in these two variables. At the three vertices the differences are
$$
 S-rG,\qquad S-r[G+c(J+K)],\qquad Sc-r[G+(1-c)(J-K)] .
$$
Substituting $r=2z$ gives integer polynomials on $[0,1]$. The [exact Bernstein test](../metricplus/CENTROID.md#exact-positivity-test) proves all three strictly positive.

Apply the [order-by-order expansion](../metricplus/INERTIA.md#keeping-two-degree-two-squares) to the right-hand kernel in brackets with that proof's $(g,h,k)=(G,J,K)$. In particular $S_{00}=25$ and $S_{20}=(3\sum_i s_i^2-25)/2$ for the normalized harmonic sums about the boost axis. Twice $SF''$ exceeds the full ordered quadratic form in the harmonic sums minus the diagonal
$$
 25[G(1)+(J(1)+K(1))/3]+\tfrac23(J(1)+K(1)) S_{20}.
$$
The degree-zero diagonal of the full form is $625a$ with $a=G_0+J_0/3+K_1/9$. After the subtraction its only coupling from degree zero is $2bS_{20}$, where
$$
 b=25(J_0/3+J_2/15+2K_1/9)-(J(1)+K(1))/3.
$$

Use a leading coordinate 1 for the even degrees at order zero. Give it diagonal $2\Delta$ with $\Delta$ the code's `DELTA` and off-diagonal entry $b$ at degree two. Keep all entries between positive degrees. The same tridiagonal pivot calculation as in the inertia proof checks this block and every other order and parity using rational squares of the off-diagonals. There is no cost for the number of copies of a positive block. The comparison gives
$$
 F''>\frac{625a-25[G(1)+(J(1)+K(1))/3]-2\Delta}{2S},
$$
the stated rational bound.
