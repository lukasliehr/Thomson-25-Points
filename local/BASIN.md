# Larger energy basin and Gram stopping test

Run `python3 local/check.py` and `python3 local/basin.py`. The latter
uses the interval arithmetic and central derivatives in `check.py`,
the same `center.txt`, and the two rational vectors in `modes.txt`.
The argument here is independent of how those vectors were found.
All decimals in the inequalities are exact rationals.

## Result

Use the center $P$, distance $d$, chart $X(t)$, horizontal space $W$ and
minimum $X_*$ from [the local proof](README.md). If $d(X,P)\le 0.021$,
then $E(X)\ge E(X_*)$ with equality only on its orbit. Consequently a
global minimizer in the ball must equal $X_*$ up to congruence and labeling.
We do not claim convexity or absence of higher critical points on the
larger ball.

A sufficient test is to find **one labeling** for which

$$\Gamma=\sum_{i<j}(x_i\cdot x_j-p_i\cdot p_j)^2\le 0.0036.$$

Thus a global lower-bound search can discard a box satisfying this test
uniformly. Squared-chord differences in place of dot-product differences
give the equivalent threshold $4\Gamma\le0.0144$.

### Why the Gram test suffices

Regard $X,P$ as matrices with 25 rows. Multiply $X$ on the right by an
orthogonal matrix making $P^TX$ symmetric positive semidefinite, which
is possible by a singular value decomposition. Write
$D=X-P$, $M=(X+P)/2$, $r=\|D\|_F$ and
$\delta=\|XX^T-PP^T\|_F=\sqrt{2\Gamma}$. Since $M^TD$ is symmetric,

$$\delta^2=\|MD^T+DM^T\|_F^2
=2\operatorname{tr}(M^TM D^TD)+2\operatorname{tr}((M^TD)^2).$$

Here $M^TM\succeq P^TP/4$ and `basis` verifies $P^TP\succ8.31 I$.
Hence $\delta\ge 2 r$, giving $r<0.043$ under the Gram test.
The same identity with $P$ replacing $M$ and the triangle inequality give

$$\delta\ge\|PD^T+DP^T\|_F-\|DD^T\|_F
\ge \sqrt{16.62}r-r^2\ge (4.076-r)r.$$

The last expression increases on $[0,0.043]$ and already exceeds
$\sqrt{0.0072}$ at $r=0.021$. This proves $d(X,P)\le r<0.021$.

## Energy proof

Write $F(t)=E(X(t))$, $g=DF(0)$,
$H=D^2F(0)+RR^T$, and $F_j$ for the homogeneous Taylor polynomial of
degree $j$ at zero. Thus $F_2(t)=t^THt/2$ on $W$.
We prove the stronger bound

$$F(t)-F(0)-g\cdot t\ \ge\ 0.00005\|t\|^2
\qquad(t\in W,\ \|t\|\le0.021).\tag{1}$$

By alignment, any configuration at distance at most $0.021$ has such a
representative. For $\|t\|\ge 10^{-6}$ this implies $F(t)>F(0)$ since
$\|g\|<10^{-57}$. For smaller chart norm the convexity argument in
[README.md](README.md) applies directly.

### Two modes and the quadratic part

Let $B$ be the $50\times 2$ matrix with rows from `modes.txt` divided
by $10^{13}$. Decompose orthogonally

$$t=d+z,\quad d=B h,\quad B^T z=0,\qquad
A=H+100BB^T.$$

In this proof $d$ without arguments denotes the vector $Bh$. Use

$$u=|h|,\quad v=\|z\|,\quad q=\sqrt{z^TAz},\quad
s=\sqrt{u^2+v^2},\quad w=\sqrt{v q}.$$

The checker verifies $A\succ0.69 I$, every entry of $B^TB-I$ is smaller
than $10^{-10}$ in absolute value, and each column of $HB-B\Lambda$ has norm
less than $10^{-8}$ for $\Lambda=\operatorname{diag}(0.008808679,0.057182419)$.
In particular $q\ge0.83 v$, $0.99999s\le\|t\|\le1.00001s$, and
$s\le 0.02101$. Expanding $t^THt$ gives

$$F_2(t)\ge 0.0044u^2+0.5 q^2-10^{-7}s^2.\tag{2}$$

Indeed $z^THz=q^2$ and $z^TB\Lambda h=0$. The two terms involving
$e=(HB-B\Lambda)h$ cost at most
$(\|Bh\|/2+v)\|e\|$ with $\|e\|\le2\cdot10^{-8}u$.
The error from replacing $B^TB$ with $I$ in $h^TB^TB\Lambda h/2$ is
below $10^{-10}u^2$. Both columns of $B$ are exactly odd under the
reflection and permutation from the local proof. In the tangent frame this
operation maps block $i$ to block $\sigma(i)$ with second coordinate
negated. Thus $F(d)=F(-d)$, in particular $F_3(d)=0$.

### Taylor coefficients checked by projection

Here and below sums over pairs count each pair once. For a pair $(i,j)$
set $c=p_i\cdot p_j$, $r=|p_i-p_j|$, $s_i=|t_i|^2$,
$\ell_i=p_j\cdot T_i t_i$, and $\ell_j=p_i\cdot T_j t_j$.
The first four changes of $x_i(t)\cdot x_j(t)$ are

$$L=\ell_i+\ell_j,\quad
Z=(T_i t_i)\cdot(T_j t_j)-c(s_i+s_j)/2,\quad
U=-(s_i\ell_j+s_j\ell_i)/2,\quad V=-c(s_i-s_j)^2/8.$$

Expanding $(2-2c)^{-1/2}$ gives the contributions used in `tensors`

$$F_{3,ij}=r^{-3}U+3r^{-5}LZ+\tfrac52 r^{-7}L^3,$$

$$F_{4,ij}=r^{-3}V+\tfrac32r^{-5}(Z^2+2LU)
+\tfrac{15}{2}r^{-7}L^2 Z+\tfrac{35}{8}r^{-9}L^4.$$

The resulting bounds are

$$|F_3(t)|\le2u^2 q+3u q^2+10.5 v^2 q,\qquad
F_4(d)\ge0,\qquad |DF_4(d)z|\le3u^3 q.\tag{3}$$

Here are details of the matrix tests establishing (3).

* For $C$ the symmetric trilinear tensor of $F_3$, define
  $M_i=3C(B_i,\cdot,\cdot)$, with $B_i$ the two columns of $B$.
  `cubic` checks $-b_i A\prec M_i\prec b_i A$ with $b_1=1.9,b_2=2.2$.
  Cauchy–Schwarz bounds $|3C(d,z,z)|$ by $3u q^2$.
* For a matrix $J$ with 50 columns, `dual_bound` checks positivity of
  $\left(\begin{smallmatrix} A&J^T\\ J&b^2 I\end{smallmatrix}\right)$,
  implying $\|Jz\|\le b q$ by Schur complementation. Applied with $b=2$
  to rows $(M_1B_1)^T,\sqrt2(M_1B_2)^T,(M_2B_2)^T$, this bounds
  $|3C(d,d,z)|$ by $2u^2 q$ since
  $\|(h_1^2,\sqrt2 h_1h_2,h_2^2)\|=u^2$.
* The Gram matrix $L_{ij}=\sum_{k,l}C_{ikl}C_{jkl}$ of the flattened
  tensor slices satisfies $L\prec10.5^2 A$. Thus
  $|C(z,z,z)|\le\|C(z,\cdot,\cdot)\|_F v^2\le10.5 qv^2$.
* `quartic` reconstructs the binary quartic $F_4(Bh)$ and the vector
  cubic $DF_4(Bh)$ from its gradients at $h=(1,0),(0,1),(1,1),(1,-1)$,
  using Euler's identity $DF_4(y)y=4F_4(y)$. A positive $3\times3$
  Gram matrix on $(h_1^2,h_1h_2,h_2^2)$ certifies nonnegativity.
  The rows of the vector cubic's coefficient matrix in the basis
  $(h_1^3,\sqrt3 h_1^2h_2,\sqrt3 h_1h_2^2,h_2^3)$ pass `dual_bound`
  with $b=3$. This basis vector has norm $u^3$.

### Pair majorant and fourth moments

For a pair, write $\Delta t=T_i t_i-T_j t_j$ and
$n(t)=\sqrt{|t_i|^2+|t_j|^2}$. Put
$x(t)=|\Delta t|/r$, $y(t)=n(t)/\sqrt r$, and

$$a(y)=\frac{1-\sqrt{1-r y^2}}{r},\qquad
G(x,y)=(1-x-a(y))^{-1}.$$

After multiplication by $r$, the absolute Taylor coefficients of the
pair energy at $\alpha d+\beta z$ are bounded coefficient by coefficient by
those of $G(\alpha x(d)+\beta x(z),\alpha y(d)+\beta y(z))$.

To see this, let $e=(p_i-p_j)/r$ and let $b$ range uniformly over the unit
circle perpendicular to $e$. For $|\xi|<r$ the exact identity

$$\frac r{|r e+\xi|}=\mathbb E_b\left[\frac1{1+(e+\mathrm i b)\cdot\xi/r}\right]$$

follows by averaging the real part $A/(A^2+B^2\cos^2\theta)$ with
$A=1+e\cdot\xi/r>0$ and $B=|\xi-(e\cdot\xi)e|/r$. The imaginary part
averages to zero and the real integral gives $1/\sqrt{A^2+B^2}$ by the
substitution $\tan\theta$. Expand the geometric series and use
$|(e+\mathrm i b)\cdot v|\le |v|$ for real $v$. The linear part of $\xi$
gives $x$. For each positive integer $k$ the sum of the two radial
contributions $|\alpha d_i+\beta z_i|^{2k}+|\alpha d_j+\beta z_j|^{2k}$
is coefficientwise dominated in absolute value by
$(\alpha n(d)+\beta n(z))^{2k}$. This follows by Cauchy–Schwarz on the
mixed inner products and by expanding the $k$th power of the sum of the
two nonnegative quadratic majorants. Since $1-\sqrt{1-t}$ has positive
coefficients in degrees $\ge1$, these radial terms give $a(y)$.
This proves the coefficient bound. For the whole tail of order at least
five we use just the one-parameter version at $t$, where $x(t)+a(y(t))<1$.

We need weighted fourth moments of these pair quantities. With
$\|f\|_4=(\sum_{i<j}r^{-1}|f_{ij}|^4)^{1/4}$, `tensors` gives

$$\|x(d)\|_4\le1.70 u,\quad \|x(z)\|_4\le2.50w,\qquad
\|y(d)\|_4\le1.41 u,\quad \|y(z)\|_4\le1.90w.\tag{4}$$

For details let $M$ be the pair matrix acting as $\Delta$ or as the
projection to the four tangent coordinates of the pair. The respective
weights in the fourth-power sums are $\lambda=r^{-5},r^{-3}$.

* With $a=MB_1,b=MB_2$ put $k=(|a|^2,\sqrt2 a\cdot b,|b|^2)^T$.
  The two matrices $\sum \lambda k k^T$ are bounded above by
  $1.70^4 I$ and $1.41^4 I$. This proves the bounds on $d$ by contraction
  against $(h_1^2,\sqrt2 h_1 h_2,h_2^2)$.
* By interval Gauss–Jordan elimination and the indicated principal blocks
  of $A^{-1}$ the checker proves $M A^{-1} M^T\prec\eta I$ with
  $\eta=0.86,0.54$. Thus $|Mz|^2\le\eta q^2$ for every pair.
  It also checks $\sum\lambda M^TM\prec\kappa I$ with $\kappa=43,20$.
  Multiplication gives $\sum\lambda |Mz|^4\le\eta\kappa q^2 v^2$.

### Higher order terms

The degree-four polynomial in $G$ is
$x^4+1.5x^2y^2+(1/4+r/8)y^4$, bounded coefficientwise by
$K=x^4+1.5 x^2y^2+0.5 y^4$.
For the tail take $x=x(t)\le0.044$, $y=y(t)\le0.026$, using $r>0.677$
and $\|t\|\le0.021$. Its degree-five-and-higher sum satisfies

$$G_{\ge5}(x,y)\le 0.05 x^4+0.10 x^2 y^2+0.07 y^4=:J(x,y).$$

For verification write $m=(1-x)^{-1}$. Then
$G=m+a m^2+a^2m^3+a^3m^3/(1-x-a)$. The binomial series gives
$0\le a-y^2/2-r y^4/8\le0.251 y^6$ since $r\le2$ and
$r y^2\le0.021^2$. In particular $a-y^2/2\le0.251 y^4$,
$a\le0.501 y^2$, $a^2-y^4/4\le0.252 y^6$ and $a^3\le0.126 y^6$.
Removing degrees zero through four in the formula for $G$ leaves terms
bounded by $x^4,x^2y^2,y^4$ times the respective factors

$$xm,\quad 2xm^2,\quad
\tfrac12 xm^2+0.251 y^2m^2+\tfrac34xm^3+
0.252 y^2m^3+\frac{0.126 y^2m^3}{1-x-0.501y^2}.$$

These factors increase in both variables. `scalars` checks the claimed
bounds at their upper endpoints by exact fractions.

Put $X=1.70u+2.50w$ and $Y=1.41u+1.90w$.
In the degree-four part the terms with zero or one occurrence of $z$
have already been treated by (3). For all remaining degree-four terms,
Hölder's inequality and (4) allow the use of the terms of $K(X,Y)$
of degree at least two in $w$. For the higher order tail use $J(X,Y)$
in full, by the triangle inequality for the weighted norms and Hölder.
Adding these bounds, `scalars` checks that the total absolute error is
at most

$$1.27u^4+7.2u^3 w+248u^2 w^2+237u w^3+85w^4.\tag{5}$$

### Final two-variable estimate

Take $s>0$ and set $a=u/s$, $b=v/s$, $e=q/s$, so
$a^2+b^2=1$, $e\ge0.83 b$. Then
$w/s=\sqrt{be}\le e/0.91$, $(w/s)^2\le e^2/0.83$,
$(w/s)^3\le b e^2/0.91$ and $(w/s)^4=b^2 e^2$.
Combining (2), (3), (5) with $s\le S_0=0.02101$ and $a\le1$ gives

$$\frac{F(t)-F(0)-g\cdot t}{s^2}
\ge0.0038a^2-0.047a^2 e+\gamma e^2,$$

$$\gamma=0.49999-S_0(3a+10.5b/0.83)
-S_0^2(248a^2/0.83+237ab/0.91+85b^2).$$

Indeed the quadratic error in (2) is absorbed using
$10^{-7}\le10^{-6}a^2+10^{-5}e^2$.
Use $0.047a^2 e\le0.0037a^2+0.15a^2e^2$. With
$2a\le0.8+a^2/0.8$ and $2b\le0.6+b^2/0.6$ we obtain

$$\gamma-0.15a^2\ge0.07a^2+0.13b^2-0.12ab\ge0.01.$$

These roundings are checked by `scalars`. The resulting lower bound
$0.0001a^2+0.01 e^2\ge0.0001$ proves (1) since
$\|t\|\le1.00001s$. The case $s=0$ is immediate.
