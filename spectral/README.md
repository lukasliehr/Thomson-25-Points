# An isolated three-dimensional eigenspace

Let $X$ have 25 distinct unit rows and let $E=\sum_{i<j}r_{ij}^{-1}$, where $r_{ij}=\|x_i-x_j\|$. Assume $X$ is stationary and $E\le243.812760299$. Put $t_{ij}=x_i\cdot x_j$, $V_i=\sum_{j\ne i} r_{ij}^{-1}$ and define the symmetric stress matrix
$$
 L_{ij}=-r_{ij}^{-3}\quad(i\ne j),\qquad
 L_{ii}=\sum_{j\ne i}t_{ij}r_{ij}^{-3}.
$$
The following results through the interval test are independent of any graph enumeration or symmetry assumption.

* $L$ has exactly one negative eigenvalue, three zeros and 21 eigenvalues **strictly greater than $11/4$**. Its kernel is precisely the column space of $X$.
* For $D=\operatorname{diag}(V_i/2)$ and $W=L+D$, the normalized weighted Laplacian $D^{-1/2}WD^{-1/2}$ has eigenvalues $0,1,1,1$ followed by 21 eigenvalues **strictly greater than $52/41$**.
* The stress kernel determines the unit Gram matrix uniquely by a linear solve with six unknowns.
* The matrix inequality $L^2-(11/4)L\succeq0$ gives a distance-box rejection test. [A checked example](box.py) rejects a product of chord intervals of width .020 even though all 625 entries of a direct interval evaluation of $LXX^T$ contain zero.

The first two conclusions are useful for distinguishing the coordinate directions from the other modes. The stress matrix acts on the 25 labels. The energy Hessian on the tangent space is a different matrix. They do not prove local stability or global optimality.

## Replay

From the repository root,

```bash
python -B tube/moments.py
python -B spectral/check.py
python -B spectral/box.py
```

The spectral comparison is rational and has 34 scalar intervals. [box.py](box.py) uses the existing Arb environment. Its floating eigensolve supplies only trial vectors. The final section below uses two additional results from the larger proof.

## From inverse cubes to harmonic frames

The stationary equations say $LX=0$. Also $L\mathbf1=-V/2$, $\mathbf1^TL\mathbf1=-E$, and $X^TV=0$. For any real label vector $v$,
$$
 v^TLv=\sum_{i<j}\frac{(v_i-v_j)^2}{r_{ij}^3}-\frac12\sum_i V_i v_i^2 .
$$
Let $\Phi_k$ be the row matrix of unit spherical harmonic features of degree $k$ with $G_k=\Phi_k\Phi_k^T=(P_k(t_{ij}))$, and put $M_k=\|\Phi_k^T\mathbf1\|^2$. The [earlier moment lemma](../tube/MOMENTS.md) supplies a polynomial $g=\sum_{k=0}^7 b_k P_k$, a number $c>0$ and nonnegative residuals $R_{ij}=1/r_{ij}-g(t_{ij})$ for $i\ne j$. With $R=\sum_{i\ne j}R_{ij}$ and $B=.479$ it gives
$$
 R\ge c M_8,\qquad R+\sum_{k=1}^7 b_k M_k<B,\qquad
 \sqrt{M_1}<.03,\quad \|X^T X-(25/3)I\|_F<5/6 .
$$
In particular $X$ has rank three and the centered columns remain independent. The unweighted inequality also gives $E>243$.

Use the degree-four polynomial $h=\sum_{k=0}^4 h_kP_k$ interpolating $(2-2t)^{-3/2}$ at $t=-1$ and matching its value and first derivative at $t=1-r^2/2$ for $r=1.64,1.087$. The Hermite error has the sign of $(1+t)$ times two squares because the fifth derivative is positive. Thus $h(t)\le (2-2t)^{-3/2}$ on $[-1,1)$. The coefficients $h_2,h_3,h_4$ are positive. Restrict to $v\perp\mathbf1,X$ and substitute this minorant for the inverse cubes. The diagonal extension at $i=j$ cancels between the two terms in the Laplacian, giving
$$
 v^TLv\ge\sum_i\left(\sum_j h(t_{ij})-V_i/2\right)v_i^2
 -\sum_{k=2}^4 h_k v^TG_kv .
$$

Write $d_k=h_k-b_k/2$ with $h_k=0$ above degree four. Since $\sum_{j\ne i}R_{ij}\le R/2$ and $|(G_k\mathbf1)_i|\le\sqrt{M_k}$, each diagonal bracket is at least $A-u$, where
$$
 A=25d_0+g(1)/2-.03|d_1|,\qquad
 u=R/4+\sum_{k=2}^7 |d_k|\sqrt{M_k}.
$$
For $a=\sum_{k=2}^7d_k^2/b_k$, Cauchy–Schwarz bounds $u$ by $R/4+\sqrt{a(B-R)}$. The calculation checks $a\ge B/4$, so the maximum occurs at $R=0$ and is below .85. Likewise
$$ |V_i-(25b_0-g(1))|\le R/2+\sqrt{(B-R)\sum_{k=1}^7 b_k}<1 .$$
For the last comparison use $\sum b_k$ over the positive degrees greater than $B$ and its product with $B$ less than 1. In particular $V_i<20.5$.

## A shared budget for diagonal and spectral errors

Set $\gamma=11/4$. For each closed interval $u\in[u_0,u_1]$ in the partition of $[0,.85]$ with step $1/40$ let $T=A-u_1-\gamma$. It suffices to show
$$
\lambda_{\max}\left(\sum_{k=2}^4 h_k G_k\right)<T .
$$
Form $F=[\sqrt{h_k}\Phi_k]_{k=2}^4$ and $D_0=\operatorname{diag}((25h_k/(2k+1))I_{2k+1})$. The checker proves $T I-D_0\succ0$. The displayed inequality follows if the largest eigenvalue of
$$
 B_0=(T I-D_0)^{-1/2}(F^TF-D_0)(T I-D_0)^{-1/2}
$$
is below one. This $21\times21$ matrix is traceless, since each feature row has unit norm. Consequently $\lambda_{\max}(B_0)^2\le(20/21)\|B_0\|_F^2$ by Cauchy–Schwarz on the other eigenvalues.

Let $z_k=h_k/(T-25h_k/(2k+1))$. Expand
$$
 \left(\sum_{k=2}^4 z_k P_k\right)^2=\sum_{k=0}^8 q_k P_k .
$$
Expanding the Frobenius norm block by block gives $\|B_0\|_F^2=\sum_{k=1}^8q_k M_k$. Indeed $\|\Phi_i^T\Phi_j\|_F^2=\sum_{a,b}P_i(t_{ab})P_j(t_{ab})$ and the constant coefficient $\sum_k z_k^2/(2k+1)$ cancels exactly against the subtracted diagonal. All needed product coefficients are checked nonnegative by rational interpolation at nine points.

The key to the estimate is that the **same moments** already control $u$. In a bin with large $u_0$ it is wasteful to spend the entire budget on the largest ratio $q_k/b_k$. For $s,\lambda\ge0$ satisfying $s b_k>q_k$ for $1\le k\le7$ and $(s-\lambda/4)c\ge q_8$, completion of squares yields
$$
 \sum_{k=1}^8 q_k M_k
 \le sB-\lambda u_0+
 \frac{\lambda^2}{4}\sum_{k=2}^7 \frac{d_k^2}{s b_k-q_k}.
$$
To see this, add $s(B-R-\sum b_k M_k)+\lambda(u-u_0)$ to the left side, absorb $q_8M_8$ in the remaining multiple of $R$, and maximize each scalar quadratic in $\sqrt{M_k}$. The checker finds trial multipliers and verifies this bound strictly below $21/20$ on every bin. The $z_k$ and $|d_k|$ in this last estimate may be rounded up and the $b_k,c$ rounded down. These changes enlarge the upper bound. The interval definition and $A$ use the original exact coefficients.

It follows that $v^TLv>\gamma\|v\|^2$ for every nonzero $v\perp\mathbf1,X$. The constant vector has negative quadratic form and the three columns of $X$ are in the kernel. The min–max principle proves the claimed spectrum.

## A normalized comparison and a linear recovery

The rank-one correction $C=L+VV^T/(4E)$ annihilates $\mathbf1,X$ and has positive eigenvalues greater than $\gamma$ on their orthogonal complement. If $v$ is $D$-orthogonal to $\mathbf1,X$, then $V^Tv=0$. Let $w$ be its Euclidean projection onto $\{\mathbf1,X\}^{\perp}$. Since the $D$-distance from $v$ to the span is minimized at zero,
$$
 v^TLv=v^TCv>\gamma\|w\|^2
 \ge \frac{\gamma}{10.25}v^TDv
$$
for $v\ne0$. Now $W\mathbf1=0$ and $WX=DX$, giving the normalized gap.

Let $U$ be any orthonormal basis matrix of $\ker L$. Then $XX^T=U M U^T$ for a symmetric positive $3\times3$ matrix $M$. The 25 linear equations $\operatorname{diag}(UMU^T)=\mathbf1$ determine it uniquely. More precisely, for every symmetric $N$,
$$
 \|\operatorname{diag}(UNU^T)\|_2\ge .175\|N\|_F .
$$
To prove this, use $P_2^2=1/5+(2/7)P_2+(18/35)P_4$ and the same traceless bound as above in dimension five. They give $\|\Phi_2^T\Phi_2-5I\|_{\rm op}<1.02$. For any symmetric $A=aI/\sqrt3+S$ with $\operatorname{tr}S=0$, the real degree-two feature can be taken as $\sqrt{3/2}(xx^T-I/3)$. Therefore
$$
 \sum_i (x_i^TAx_i)^2\ge
 (25/3)a^2-\frac{2(5/6)}{\sqrt3}|a|\|S\|_F
 +\tfrac23(5-1.02)\|S\|_F^2
 \ge2.6\|A\|_F^2.
$$
The last comparison is a rational two-by-two determinant check. Write $X=UR$. Then $\|R\|_{\rm op}^2<9.17$ and apply the estimate to $A=R^{-1}NR^{-T}$.

## An interval test on the 300 chords

The spectrum implies $L^2-\gamma L\succeq0$. Fix any trial vector $z$, let $L_0$ correspond to the interval midpoints and $p=L_0z$. For $\Delta=L-L_0$, the tested expression is
$$
 \|p\|^2-\gamma z^Tp+(2p-\gamma z)^T\Delta z+\|\Delta z\|^2 .
$$
For any fixed $a$, $a^TLz$ is a sum of univariate functions $A/r^3-B/r$ with $A=(a_i-a_j)(z_i-z_j)$ and $B=(a_i z_i+a_j z_j)/2$. The derivative $(Br^2-3A)/r^4$ gives a directed upper bound on the variation from each midpoint. The checker uses this once for the cross term and once for each row for the squared term. A strictly negative upper bound excludes the entire product of chord intervals. No verification of the numerical eigenvector used to propose $z$ is required.

The example normalizes the rows of the rational candidate reference after multiplying its first two coordinates by 21 and the third by 20. It takes the full closed radius-.010 intervals around all 300 resulting lengths. Their independent energy lower bound lies below the feasible cutoff. The baseline uses natural interval arithmetic in $\sum_{j\ne i} r_{ij}^{-3}(t_{ij}t_{ik}-t_{jk})$. This comparison does not imply the spectral test dominates every possible interval evaluation of stationarity.

## A common Schur complement for all remaining maps

Now also assume the [inertia](../rigorous/INERTIA.md) and [alignment](../focus/README.md) conclusions for the matched candidate center $P$. For every centered $v$, the squared norm of its projection onto $\operatorname{span}(\mathbf1,X)$ is at most $\|X^Tv\|^2/\mu$ with $\mu=25/3-.348-.03^2/25$. This follows by centering the columns of $X$. Since the $V_i$ differ from a common constant by less than one and $E>243$, subtracting the rank-one term from $C$ gives
$$
 v^T(L+.345\,XX^T)v\ge2.724\|v\|^2 .
$$
For $v$ also orthogonal to $P$, the projection bound $\|(I-P(P^TP)^{-1}P^T)X\|_F^2<1.765$ gives
$$
 v^TLv\ge\left(\gamma(1-1.765/\mu)-25/(4\cdot243)\right)\|v\|^2>2.11\|v\|^2
$$
for $v\ne0$. Thus for any orthonormal basis matrix $Q$ of $\{\mathbf1,P\}^{\perp}$, the $21\times21$ block $Q^TLQ$ is uniformly invertible. Eliminate it in an orthogonal basis extending $Q$. The remaining $4\times4$ Schur complement has rank one and is negative semidefinite by inertia additivity. Its entry in the constant direction is strictly negative. Consequently all six independent entries of its lower three-by-three block are fixed by its first row. This is a necessary test on the distances, with no free choice of a candidate kernel or orientation. It leaves continuous regions to resolve.
