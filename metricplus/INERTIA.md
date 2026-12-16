# An inertia bound from two stationary comparisons

For any stationary tuple of 25 distinct unit vectors with unordered Coulomb energy $E\le U=243.8127603$, put the vectors in the rows of $X$ and write $J=X^TX-(25/3)I$. Then
$$
\boxed{-.1934I\prec J\prec.202I,\qquad \|J\|_F<.274.}
$$
This strengthens the [earlier estimate](../rigorous/INERTIA.md) and is independent of every triangulation, numerical lower-bound tree and local comparison. It also applies to stationary points other than minima. A global minimizer meets the cutoff by the [feasible upper bound](../local/README.md).

Run `python -B metricplus/inertia.py` from the repository root. The standard-library checker uses [inertia.json](inertia.json) and the [polynomial routines and notation](CENTROID.md) of [centroid.py](centroid.py). It requires no numerical optimizer and does not assume the centroid bound.

## A quadratic variation

Use any unit vector $u$, $s_i=u\cdot x_i$, $Q=u^TJu=\sum_i s_i^2-25/3$. For each pair let $r=|x_i-x_j|$, $t=x_i\cdot x_j$, $c=1-r^2/4$, $M=(s_i+s_j)/2$, $D=(s_i-s_j)/2$. Dot the tangent force equation at $i$ with $s_i u$, sum over $i$ and divide by two. Grouping by unordered pairs gives
$$
0=\sum_{i<j} L_{ij},\qquad
L_{ij}=\frac{s_i s_j-t(s_i^2+s_j^2)/2}{r^3}
=\frac{(1-t)M^2-(1+t)D^2}{r^3}.
$$

Each of the two integer records provides $a>0$, $b$ and coefficients of three Legendre polynomials $g,h,k$ of degrees at most 19, 17, 18. We prove
$$
\frac a r+b L_{ij}\ \ge\
g(t)+h(t)\frac{s_i^2+s_j^2}{2}+k(t)s_i s_j. \tag{1}
$$
After multiplying by $r$, the difference is affine in $M^2,D^2$. The midpoint and half-difference of the two unit vectors are orthogonal with squared lengths $c,1-c$. Their squared projections on $u$ therefore lie in the triangle with vertices $(0,0),(c,0),(0,1-c)$ by Bessel's inequality, including the degenerate case $r=2$. With $R=a-rg(t)$ the three vertex tests are
$$
R>0,\quad
2R+c[b-2r(h(t)+k(t))]>0,\quad
2R-bc-2r(1-c)(h(t)-k(t))>0.
$$
The [integer Bernstein test](CENTROID.md#exact-positivity-test) checks the three polynomials after $r=2z$, $t=1-2z^2$ on the whole closed interval $0\le z\le1$. The first record uses 25, 16, 22 terminal intervals and the second uses 21, 27, 16.

## Keeping two degree-two squares

Use the [harmonic sums and multiplication formula](CENTROID.md#harmonic-notation) $S,T,V$. Write $g_j,h_j,k_j$ for the coefficients and use zero outside their ranges. Sum (1) over ordered distinct pairs and remove the polynomial diagonal after applying the addition formula. Then
$$
2aU\ \ge\
\sum_{j=0}^{19}\left(g_j\|S_j\|^2+h_j S_j\cdot V_j+k_j\|T_j\|^2\right)
-25g(1)-(h(1)+k(1))(Q+25/3). \tag{2}
$$

Fix the order $m$. Applying the recurrence twice to $V$ and once to $T$ leaves only the diagonal and couplings between degrees two apart. For $j\ge\max(1,m)$ put $t_j=2j+1$, $A=(j+1)^2-m^2$ and $B=j^2-m^2$. The diagonal matrix entry at $j$ is
$$
g_j+h_j\left(\frac{A}{t_j(t_j+2)}+\frac{B}{t_j(t_j-2)}\right)
+\frac{A k_{j+1}}{(t_j+2)^2}
+\frac{B k_{j-1}}{(t_j-2)^2}.
$$
The off-diagonal entry between $j$ and $j+2$ is
$$
\sqrt{A((j+2)^2-m^2)}
\left(
\frac{h_j}{2t_j(t_j+2)}
+\frac{h_{j+2}}{2(t_j+4)(t_j+2)}
+\frac{k_{j+1}}{(t_j+2)^2}
\right).
$$
The diagonal formula follows by taking a step up and a step down, or the reverse, in the $h$ term and the squared coefficients in the $k$ term. The off-diagonal formula uses two steps in the same direction or the product of the two coefficients in $T_{j+1,m}$. There is one copy per real component of a given order.

Set $d_0,d_2$ to the positive integers in each record. Subtract $d_0$ from the diagonal entry at $(j,m)=(2,0)$ and $d_2$ at $(2,2)$. Separate the degrees by parity. Every resulting tridiagonal matrix on degrees $j\ge1$ has positive pivots. The checker uses exact rational elimination with the squared off-diagonals and verifies 209 pivots per record, counting a repeated matrix once. The part of the quadratic form involving only positive degrees is consequently at least
$$
d_0 S_{20}^2+d_2\|S_{22}\|^2.
$$

For the omitted degree zero, $S_{00}=25$ and $S_{20}=3Q/2$. The terms involving $S_{00}$ in the sum in (2) are
$$
625(g_0+h_0/3+k_1/9)+25(h_0+h_2/5+2k_1/3)Q .
$$
Indeed $V_{00}=S_{00}/3+2S_{20}/3$, $T_{10}=S_{00}/3+2S_{20}/3$ and the coefficient of $S_{00}$ in $V_{20}$ is $2/15$.

Combining terms gives the directional inequality
$$
C Q+\frac94 d_0 Q^2+d_2\|S_{22}\|^2\le H, \tag{3}
$$
where
$$
\begin{aligned}
C&=25(h_0+h_2/5+2k_1/3)-h(1)-k(1),\\
H&=2aU-625(g_0+h_0/3+k_1/9)
 +25\big(g(1)+(h(1)+k(1))/3\big).
\end{aligned}
$$

## Passing to eigenvalues

Since $J$ is traceless, write its least and greatest eigenvalues as $-p,q$ with $p,q\ge0$. The remaining eigenvalue is $p-q$. Thus $p\le 2q$, $q\le 2p$. Set $F=\|J\|_F$ so $F^2=p^2+q^2+(p-q)^2$. Take $u$ to be an extreme unit eigenvector, completing it by the other eigenvectors as azimuthal axes. If their eigenvalues are $y,z$, the order-two formula gives
$$
\|S_{22}\|^2=\tfrac34(y-z)^2=\tfrac34(2F^2-3Q^2).
$$
Indeed the two components at each point with horizontal coordinates $v,w$ are $(\sqrt3/2)(v^2-w^2,2vw)$. The second component sums to zero in these axes, and $y+z=-Q$.

Use the first record, with $C<0$, at $Q=-p$ and the second, with $C>0$, at $Q=q$. With $x=p$ or $q$, respectively, discarding the last square in (3) gives $|C|x+9d_0x^2/4\le H$. The checker compares with the value at .1934 or .202 and proves the two strict eigenvalue bounds.

Now suppose $F\ge R=.274$. Keeping both squares in (3) forces
$$
|C|x+\frac94(d_0-d_2)x^2+\frac32d_2R^2\le H.
$$
The derivative of the left side is positive at zero and at the preceding upper bound on $x$, hence throughout. Its checked value at $P=.18805$ for the first record and $Q_* = .1989$ for the second exceeds $H$. This implies $p<P$ and $q<Q_*$. On the convex cone $p,q\ge0$, $p\le2q$, $q\le2p$, both partial derivatives of $p^2+q^2+(p-q)^2$ are nonnegative. The segment to $(P,Q_*)$ lies in that cone, giving
$$
F^2\le P^2+Q_*^2+(P-Q_*)^2<.274^2,
$$
a contradiction.
