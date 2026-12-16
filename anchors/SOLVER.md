# A globally convergent four-point reconstruction

The [residual estimate](README.md) applies when a good trial is available. Here is a way to generate a trial from scratch and to enclose a possible completion on a whole box of 39 coordinates. Run [solver.py](solver.py) after the [matching proof](README.md), [reference tests](../softplus/README.md) and [box code](box.py).

Take four upper bounds $R_i<\sqrt2$ on the short lengths and twelve positive lower bounds $\lambda_{ij}\le2$ on the cross lengths. Write $L=3.1$ and define
$$
 g(s)=\frac{2-s^2/4}{s^3},\qquad \tau_i=\min\{1,1/(L R_i^3)\},
 \qquad
 q^2=\sum_i(1-\tau_i)^2+\sum_{i\ne j}\big(g(\lambda_{ij})/L\big)^2 .
$$
**Whenever $q<1$, an explicit map on the product of four closed three-dimensional unit balls is a contraction with rate at most $q$.** Its unique fixed point contains every anchor-balanced solution satisfying the specified lengths, in the sense that any such solution is that fixed point. The fixed point can be spurious. In particular its rows may have norm below 1 or fail the specified lengths.

## Extending one interaction to the closed ball

Fix a unit anchor $a$, set $\Pi=I-aa^T$, and take a cross floor $\lambda$. With $b=1-\lambda^2/6$ put
$$
 Q(y)=2-2a\cdot y+b(|y|^2-1),\qquad
 F(y)=\Pi y\,\max(\lambda^2,Q(y))^{-3/2}.
$$
For unit $y$ with chord at least $\lambda$ this is the exact tangential force. We claim its Lipschitz constant on the **solid ball** is at most $g(\lambda)$.

In the constant-denominator part this follows from $\lambda\le2$. In the other part write $z=\Pi y$ and $\xi=1-|y|^2$. Direct differentiation using $|a-by|^2=(1-b)^2+bQ$ gives
$$
 DF\,DF^T=Q^{-3}\left[\Pi+\left(\frac{3b}{Q}+\frac{9(1-b)^2}{Q^2}\right)zz^T\right].
$$
The identity
$$
 |z|^2=Q-Q^2/4-\xi(1-b+bQ/2)-b^2\xi^2/4
$$
bounds this derivative's squared norm by
$$
 Q^{-3}\left[1+(1-Q/4)\left(3b+\frac{9(1-b)^2}{Q}\right)\right].
$$
This decreases for $\lambda^2\le Q\le4$ and at $Q=\lambda^2$ equals $g(\lambda)^2$. Integrate on any straight segment in the ball, split at the at most two crossings of $Q=\lambda^2$.

## Extending the anchor inverse

Given $S\in a^\perp$ from the other charges, set
$$
 u=\min\left(R^2,\frac{2}{1/4+\sqrt{1/16+4|S|^2}}\right),
 \qquad T_{a,R}(S)=(1-u/2)a-u^{3/2}S .
$$
When the second argument attains the minimum, this is the unit solution at chord $\sqrt u$ producing force $-S$. Two such solutions are at distance at most $R^3$ times their input difference by [inequality (3)](README.md#force-comparison). On the inner disk where the first argument is smaller, this is an affine map into the planar disk bounded by the same circle of unit solutions. Its Lipschitz constant is $R^3$ there. Splitting a line at the circle proves the same bound on the entire tangent plane.

## Iterating the two extensions

For each retained anchor $a_i$, let $S_i^0$ be the sum of its interactions with the other 20 retained labels. For a tuple $y$ in the product of closed balls, take
$$
 \mathcal T_i(y)=(1-\tau_i)y_i+
 \tau_i T_{a_i,R_i}\left(S_i^0+\sum_{j\ne i}F_{a_i,\lambda_{ij}}(y_j)\right).
$$
All summands inside the parentheses are tangent to $a_i$. A compatible anchor-balanced completion is fixed by $\mathcal T$. Each output lies in the closed ball. The vector of four row distances between two outputs is bounded componentwise by the nonnegative matrix with diagonal $1-\tau_i$ and off-diagonal entries $\tau_i R_i^3 g(\lambda_{ij})$, applied to the vector of input distances. Its Frobenius norm is at most $q$ because $\tau_iR_i^3\le1/L$.

The contraction theorem therefore applies from every initial point. From zero, the exact iterate after $k$ steps differs from the fixed point in joint norm by at most $2q^k$. For computation, a stronger test uses any proposal $y$ in the product of balls and bounds the error by
$$
 \|\mathcal T(y)-y\|/(1-q).
$$
The checker starts at zero and takes 48 midpoint steps with projection to the closed ball. Only the last residual needs interval verification. A finite interval for $q$ with upper bound below one is required. When the proposal rows are nonzero, they can be normalized and used in the separate [endpoint estimate](README.md#interpolating-two-endpoint-estimates). If the trial guards pass, this last bound applies to **all** completions for that matching of score below .85, even if they violate the particular $R,\lambda$ used in generating the trial.

## Availability and limits

For every matching supplied by the [25-map test](README.md), with actual score below .85, there exist bounds on a mesh of width $1/500$ giving $q<.964$. Round short lengths up and cross lengths down. The former are at most 1.176 after rounding and the latter at least .924 by the edge and nonedge tests. We have
$$
 g(s)\le2.178/s^4
$$
by maximizing $s(2-s^2/4)$ at $s^2=8/3$. The derivatives in absolute value of the unsquared entries in the original score, namely $(1-1/(Lr^3))_+$ and $2.178/(Ls^4)$, are bounded by 5.2 on these ranges where defined. In the first case use $3/(Lr^4)\le3/r$ on the active piece. The norm of the resulting 16-vector increases by less than or equal to $4(5.2)/500$. Hence $q<.922+4(5.2)/500<.964$.

This mesh proves the availability of finite length bounds. It would be expensive to try its full Cartesian product. Length boxes already available in a branch can be used directly, and the final normalized trial can bypass the mesh entirely on successful boxes. The verifier demonstrates this on each of the four 39-coordinate boxes with half-width .0001. It uses $R_i=.75$ and cross floors in tenths, checks the reference lengths, verifies all four contraction rates below .691 in the printed examples, and passes both the conditional and unrestricted matching tests. These results leave the rest of the 39-coordinate domain open.

A smaller finite choice rounds the **squared** entries of (1). Set $t_0=0$ and $t_{k+1}=1.07t_k+.00122$. Round each squared entry $u$ up to its first positive level $t_k\ge u$. The sum of the levels is at most $1.07(.85)+16(.00122)<.964^2$. The corresponding radii and floors are
$$
 R_k=[L(1-\sqrt{t_k})]^{-1/3},\qquad
 \lambda_k=[2.178/(L\sqrt{t_k})]^{1/4}.
$$
The short terms require at most 54 levels by the 1.175 bound, and $R_{54}<1.193$. For cross terms the minimum at chord 2 exceeds $t_1$ and is below $t_2$, while $t_{58}>.85$. The 57 cross levels from 2 through 58 suffice. [The rational check](solver.py) verifies the constants. The full product of choices is still large.
