# A support bound from axial force comparisons

Assume 25 distinct unit vectors are stationary for the unordered reciprocal-chord energy, with $E\le U=243.8127603$ and every chord at least .5838. Then
$$
 \boxed{\min_{\|u\|=1}\max_i u\cdot x_i>.812.}
$$
This strengthens the [earlier support estimate](../fan/README.md) under the additional stationarity and separation hypotheses. A global minimizer meets these hypotheses by the [feasible upper bound](../local/README.md) and [separation proof](../marked/README.md), which uses the slightly smaller cutoff 243.812760299. No graph enumeration is needed.

In particular the origin is in the hull interior. Every supporting face lies on a circle of radius at most $\sqrt{1-.812^2}<.5838$, so **all cofacial chords are below $2(.5838)<1.168$**. Every chord triangle in any triangulation of the facets has circumradius below .5838, strictly smaller than each of its sides. By the sine rule its three Euclidean angles are all above $30^\circ$, hence below $120^\circ$.

Run `python -B globalplus/support.py` after the separation proof. The [checker](support.py) uses [integer data](support.json), the polynomial and matrix arithmetic from [radial.py](radial.py) and [fan/cover.py](../fan/cover.py), NumPy and python-flint. It took about half a second on Worldstream. The numerical fit does not enter the proof.

## A point and a pair comparison

Suppose a unit vector $u$ has $s_i=u\cdot x_i\le d=.812$ for every label. For a distinct pair write $s=s_i$, $s'=s_j$, $r=|x_i-x_j|$, $t=1-r^2/2$. For $k=0,1,2,3$ put
$$
 F_k=\frac{s^k(s'-ts)+(s')^k(s-ts')}{r^2}.
$$
Each $\sum_{i<j}F_k/r=0$ by dotting the tangential force at $x_i$ with $s_i^ku$ and summing over all labels.

Use the integers as stored, without dividing by the positive multiplier $S$. For each row $(a,b,C)$ with $0\le a\le b$, $a+b\le4$, the list $C$ gives coefficients $C_\ell$ of $C(t)=\sum_{\ell=0}^{19-b}C_\ell P_\ell(t)$ in Legendre polynomials normalized at 1. Put
$$
 K_{ij}=\sum_{\rm rows} C(t)\frac{s^a(s')^b+s^b(s')^a}{2},\qquad
 Q(s)=\sum_{\ell=1}^{19}q_\ell P_\ell(s).
$$
Define $K_{ii}$ by the same polynomial at $t=1$ and $s=s'$. We check
$$
 S+\sum_{k=0}^3 f_k F_k\ge r K_{ij},\qquad
 Q(s)-K_{ii}/2\ge z\quad(-1\le s\le d). \tag{1}
$$
The second comparison takes 14 terminal Bernstein intervals after substituting $s=-1+(1+d)x$. The first comparison is proved below on the full possible pair domain, even without the upper bound $d$ on the two projections.

## The quadratic form on all 25 points

Use the [scaled harmonic sums and multiplication matrix](RADIAL.md#harmonic-matrices), now summed over all 25 points. In one real component of order $m$, write $y_\ell$ for the sum of the normalized features divided by $\lambda_{\ell m}$, where
$$
 \lambda_{\ell m}^2=\frac{(\ell+m)!}{(2-\mathbf1_{m=0})(\ell-m)!},\quad
 T_{\ell,\ell+1}=\frac{\ell+1+m}{2\ell+1},\qquad
 T_{\ell,\ell-1}=\frac{\ell-m}{2\ell+1}.
$$
The indices run from $m$ to 19. The sum after multiplying each feature by the $a$th power of its projection is $\lambda_{\ell m}(T^ay)_\ell$. The row degree restriction ensures that all required paths in these powers stay within the index range. By the addition formula, $\sum_{i,j}K_{ij}$ is the sum over orders and real components of $y^T Z_m y$, where the symmetric matrices have forms
$$
 y^T Z_m y=\sum_{\rm rows}\sum_{\ell=m}^{19-b}
 C_\ell\,\lambda_{\ell m}^2(T^ay)_\ell(T^by)_\ell.
$$
For order zero $y_0=25$. Replace the leading coordinate by 1, the leading diagonal by $2\Delta$ with $\Delta$ the integer `loss`, and the off-diagonal entries in its row and column by $25(Z_0)_{0\ell}-q_\ell$. The checker verifies positive rational pivots for this modified block and all unmodified positive orders. Thus
$$
 \frac12\sum_{i,j}K_{ij}
 \ge \frac{625}2(Z_0)_{00}-\Delta+\sum_i Q(s_i)
$$
using the original $(Z_0)_{00}$ in the constant. Divide the pair inequality in (1) by $r$, sum, and remove the polynomial diagonal. The force terms cancel. This gives
$$
 E\ge \frac{625(Z_0)_{00}/2-\Delta+25z}{S}
   =U+\frac{173746671359}{300000000000000}>U.
$$
This contradiction proves the support bound.

## Exact pair test

Write $c=1-r^2/4$, $M=(s+s')/2$ and $D=(s-s')/2$. The midpoint and half-difference of the two sphere points are orthogonal with squared lengths $c,1-c$. Their projections therefore admit the parameterization
$$
 r=\frac{4v}{1+v^2},\quad
 M=\frac{1-v^2}{1+v^2}\,x,\qquad
 D^2=\frac{4v^2}{(1+v^2)^2}(1-x^2)y ,
$$
for $.1491\le v\le1$, $-1\le x\le1$, $0\le y\le1$. Indeed the first expression increases on this range, starting below .5838. For $r<2$ use Bessel's inequality and take $x=M/\sqrt c$. At $r=2$ take $x=0$. Both sides of the comparison are even in $D$.

Set $L=1+v^2$. Multiplying the difference in (1) by $L^{39}$ gives a polynomial of degrees at most $(78,4,2)$. The code forms $L^{2\ell}P_\ell(1-8v^2/L^2)$ by the Legendre recurrence, checking every division by exact reconstruction. In each symmetric monomial it expands $(M+D)^a(M-D)^b$ and keeps the even terms. The force contribution uses
$$
 F_k=\sum_{2h\le k}\binom{k}{2h}M^{k+1-2h}D^{2h}
 -\sum_{2h+1\le k}\binom{k}{2h+1}
     M^{k-1-2h}D^{2h}\,c(1-x^2)y .
$$
This follows by substituting $s=M+D$, $s'=M-D$ and using $D^2=(1-c)(1-x^2)y$.

The [power-to-Bernstein conversion](RADIAL.md#exact-checks) acts on each axis separately using arbitrary-precision integers. Each basis monomial is padded to the full degree on its axis. In the first axis, after affine normalization to $[0,1]$, multiply Bernstein coefficient $i$ by $3^i4^{78-i}$. This preserves the required sign test on the whole interval. It replaces that coordinate by $3w/(4-w)$ and multiplies the polynomial by $(4-w)^{78}>0$. The substitution maps $[0,1]$ onto itself.

Finally divide all coefficients by one positive integer with downward rounding so each has magnitude at most $2^{58}$. The resulting polynomial bounds the scaled polynomial below by nonnegativity of the tensor Bernstein basis. The checker uses both closed children at each midpoint subdivision, rounding the de Casteljau averages downward by signed right shift. All additions and range differences have magnitude at most $2^{59}$ and fit signed 64-bit integers. The choice of splitting axis affects only the cost. Every terminal box must have all lower coefficients nonnegative. The proof uses 436 terminal boxes.
