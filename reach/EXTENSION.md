# Graph 430 and the full affine line

Let $p,q$ be the two 69-dimensional dot vectors in the [segment certificate](README.md), $L=\|q-p\|$ and $s=(q-p)/L$. For a putative global minimizer whose actual triangulation is 430 in this labeling, write
$$
y(X)=p+x s+z,\qquad z\perp s.
$$
**If $\|z\|\le .054$, then $X$ is in the candidate orbit.** The conclusion includes flat triangulations and both choices of ambient orientation. The [earlier graph-independent result](README.md) with radius .081 still applies over the segment.

Run `python -B reach/caps.py` after `reach/replay.py`, the [moment proof](../tube/MOMENTS.md) and the [new inertia inequality](../rigorous/INERTIA.md). The last inequality supplies $\|X^TX-(25/3)I\|_F<.45$. The two new centers cost two quartic matrix checks. Their precise coordinates are in [before.txt](before.txt) and [after.txt](after.txt).

## Which part of the line needs new work?

For $0\le x\le L$ the radius-.081 comparison applies. For $x<0$ let $a=-x$ and for $x>L$ let $a=x-L$. When $a\le .084$, either endpoint comparison suffices since $.084^2+.054^2<.010$.

| End | New station covers | Angular test begins at | Dot radius at the new center |
|---|---|---:|---:|
| Candidate | $.084\le a\le .112$ | .112 | .091 |
| 9050 | $.084\le a\le .120$ | .120 | .087 |

The two rational centers use the same stereographic convention as the interior stations. They approximate critical points with the projection fixed at distance .098 beyond the endpoint. The equations defining a constrained critical point only suggest the data. The proof checks the actual gradient error at each rational center.

## Local inequalities

At a station $P$ let $r$ be the last column of the table. The checker verifies the two projection errors are below $10^{-8}$ and bounds the distance to the line by using the norm of the whole error at the targeted projection. Thus, for $h$ the largest $\lvert a-.098\rvert$ in that row plus $10^{-8}$,
$$
\|y(X)-y(P)\|^2
\le h^2+(.054+\|y(P)-(p+x_0s)\|)^2<r^2
$$
with $x_0=-.098$ or $L+.098$.

The proof follows [the area and quartic estimates](../tube/README.md) with the following changes. The station passes the orientation and vertex-link tests for the central triangles. The angles around each vertex sum to $2\pi$ at the station and in a neighborhood. At $X$ this is known directly because the hull triangulation is specified and the origin is interior. Thus the same area identity applies without a perturbative test for folded triangles.

* The four radii in the area estimate are $jr/4$, $1\le j\le4$. The verified Hessian constants are $13,17,25,70$, with weighted average $(7\cdot13+5\cdot17+3\cdot25+70)/16<21$. Hence the bound for the normal component in the stress calculation becomes $(21r^2+.1(.033)^2)/.88$. The stronger inertia inequality and the same polar comparison put the aligned configuration within .48 of $P$ in Frobenius norm.
* The edge cosines are in $(0,.78)$ and the sines below .90. The remainder in the dot expansion is bounded by $.319d^3+.24d^4$ because $.90/\sqrt 8<.319$. The inverse metric norm is below 1.914, the cubic contraction constant below .916 and the ratio $d/\kappa$ below 1.98. As in the original contraction the latter means $d\le1.98\kappa$ including the zero case. Starting at $d=.48$, test both endpoints at each of the successive cutoffs $.17,.13,.115,.106$. The scalar function $r+.916u^2+.319d^3+.24d^4-u$ is convex. A negative upper bound at both ends excludes the intervening interval for $\kappa$.
* Set $K=.106$, $d=1.98K$. In the projected comparison use $\beta=.035$, the checked scalar multiplier $w$ in the first line of the station file, and the directional quadratic bound .321. Put $b=h+.321 K^2+.319d^3+.24d^4$. The [projection proof](README.md) and its quartic matrix test give the lower bound
$$
E(P)-.8(|w|b+10^{-10}d)-\beta b^2/2.
$$
The values exceed 243.8127885 and 243.8127645 respectively. Both contradict the feasible upper bound.

## Farther along the line

The [angular argument](README.md) checks the finite intervals from the two table entries up to .32 by closed bisection. The sign of both affine parts excludes the remaining rays. The wider radius benefits from one extra determinant estimate.

For the three reference dots $c$ of a triangle and $D(c)=1-\sum c_i^2+2c_1c_2c_3$, set $g_i=c_jc_k-c_i$. In the Taylor integral the increment $v$ on this triangle satisfies $\|v\|\le R$ at the current integration radius. In addition to the coordinate bounds, use
$$
D(c+v)\ge D(c)-2R\|g\|-2R^2-2(R/\sqrt3)^3.
$$
Indeed, the quadratic term is $v^T(G-2I)v$ where $G$ has ones on its diagonal and $G_{ij}=c_k$ for distinct indices. The checker establishes $G\succ0$ by the principal minors. The cubic estimate follows from AM–GM on $v_i^2$. The Hessian calculation can therefore intersect its determinant enclosure with this lower half-line. The argument bounds the Hessian on the ball, which contains every Taylor path used by the comparison.
