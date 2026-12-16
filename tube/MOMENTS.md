# Global centroid and inertia control

For any **stationary** tuple of 25 distinct unit vectors with
$E\le U=243.812760299$,

$$\left|\sum_i x_i\right|<0.03,\qquad
\left\|X^TX-\frac{25}{3}I\right\|_F<5/6.$$

Thus the ordinary centroid has norm below $0.0012$. No graph information
is used. The auxiliary calculation `python -B tube/moments.py` is entirely
rational.

## Two polynomial bounds

Let $f(t)=(2-2t)^{-1/2}$ and use the degree-seven interpolant
$g=\sum_{k=0}^7 b_k P_k$ matching $f,f'$ at $t_j=1-r_j^2/2$ for
$r_j=1.9421,1.7008,1.2906,0.7477$. Here $P_k$ are Legendre polynomials
with $P_k(1)=1$. Set
$h(t)=5\prod_j(1-2(1-t)/r_j^2)$ and
$0.0024 h^2=\sum_{k=0}^8 c_k P_k$.

The checker computes both expansions, verifies all $b_k,c_k>0$ and
$625c_0\ge25\sum c_k$, and proves

$$f(t)-g(t)\ge0.0024 h(t)^2\qquad(-1\le t<1).$$

Indeed $1-r(g+0.0024 h^2)(1-r^2/2)$ has degree at most 17 and a double
zero at every $r_j$ by interpolation. Divide by $\prod_j(r-r_j)^2$
and reconstruct the degree-at-most-nine quotient $q$ from ten values.
Its coefficients through degree four are positive and those from degree
five on are negative. Hence $q(r)/r^4$ decreases on $(0,2]$, and
$q(2)>0$.

## Centroid estimate

The spherical harmonic addition formula supplies real unit feature
vectors $Y_k(x)$ with $Y_k(x)\cdot Y_k(y)=P_k(x\cdot y)$.
Write $M_k=|\sum_i Y_k(x_i)|^2$ and $t_{ij}=x_i\cdot x_j$.
For $i\ne j$ put $R_{ij}=f(t_{ij})-g(t_{ij})$,
$R=\sum_{i\ne j} R_{ij}$ and $Z=\sum_{k=1}^7 b_k M_k$.
The polynomial bounds and the checked rational comparisons give

$$0\le c_8M_8\le R,\qquad
R+Z=2E-625b_0+25 g(1)<0.479.$$

Use $M_2=\tfrac32\|X^T X-(25/3)I\|_F^2$ and $b_2>0.478$ for
the inertia estimate. In particular $X^TX\succ7.5 I$.

Let $m=\sum_i x_i$ and $V_i=\sum_{j\ne i} f(t_{ij})$.
Sum all 25 tangent forces and group by unordered pairs. Each pair
contributes $(x_i+x_j)/(2r_{ij})$, so $\sum_i V_i x_i=0$.
Separating degrees zero and one gives

$$[(25b_0-g(1))I+b_1 X^TX]m
=-\sum_{i\ne j}R_{ij}x_i-\sum_{k=2}^7 b_k T_k\sum_i Y_k(x_i),$$

where $T_k=\sum_i x_i Y_k(x_i)^T$.
The matrix on the left exceeds $24.5 I$ because $25b_0-g(1)>19.48$
and $b_1>0.67$. By the three-term recurrence,

$$\|T_k\|_F^2=\sum_{ij}t_{ij}P_k(t_{ij})
=\frac{k M_{k-1}+(k+1)M_{k+1}}{2k+1}.$$

The coefficients of $M_1,\ldots,M_8$ in
$\sum_{k=2}^7 b_k\|T_k\|_F^2$ are bounded respectively by
$2.1(b_1,\ldots,b_7,c_8)$, as checked by exact arithmetic.
Thus by Cauchy–Schwarz

$$24.5|m|\le R+\sqrt{2.1Z(Z+R)}
\le (1+2.1/4)(Z+R)<24.5\cdot0.03.$$

The middle step uses $\sqrt{2.1Z(Z+R)}\le Z+(2.1/4)(Z+R)$.
