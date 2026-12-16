# Deleting one endpoint of a short edge

**A minimizing configuration is determined, up to orthogonal transformations, by the conformal class of 24 of its points and a distinguished retained label.** Label one endpoint of a chord of length at most .75 as the point to delete, and its other endpoint as the distinguished anchor. The assertion holds for any such choice. Only the 24-point class and the anchor label must agree between two proposed completions.

This gives a second continuous reduction, to 42 real parameters. It is an alternative to the [44-coordinate chart](README.md). The two dimension savings in the two charts cannot be added. We include a quantitative inverse estimate for use with interval boxes. The argument does not prove that the candidate is the global minimum.

## Assumptions and conclusion

A minimizer admits the required short chord. In any hull triangulation, assume every edge has length at least .75. All 46 spherical triangles have sides in $[.75,1.175]$ by [the cofacial bound](../marked/EDGE_BOUND.md). For their three edge dot products $x,y,z$, the spherical area is
$$
 2\arctan\frac{\sqrt{1-x^2-y^2-z^2+2xyz}}{1+x+y+z}.
$$
The determinant is positive on the whole box by separate concavity and the eight vertex tests. Holding the other two arguments fixed, the area derivative in $x$ has the sign of $y+z-1-x$, so a minimum is attained at a box vertex. [omit.py](omit.py) checks by rational arithmetic that all eight areas exceed $4\pi/46$, using $\arctan t\ge t-t^3/3$ and $\pi<22/7$. This contradicts the total area $4\pi$. The interior-origin property follows from the earlier [support bound](../fan/README.md).

The comparison works for a slightly larger class of trials. Require

* 25 unit vectors with every chord at least .58 and the specified anchor-to-missing chord at most .75,
* $\|\sum x_i\|\le .017$, $\lambda_{\max}(X^TX)\le 8.54$ and $V_i=\sum_{j\ne i}r_{ij}^{-1}\le20.6$ at every label,
* exact tangential force balance at the anchor and a tangential gradient of norm at most .1 at the missing point.

For a global minimizer these follow from [separation](../marked/README.md), [centroid](../metricplus/CENTROID.md), [inertia](../metricplus/INERTIA.md), the [potential bound](../spectral/README.md) and stationarity.

Let two trials $X_+,X_-$ have the same ordered 24 retained points up to a Möbius transformation, allowing a reflection. Use a rotation or reflection to remove the orthogonal part of this transformation. Its boost part has rapidity $2t\ge0$. With $g(X)=\tfrac12\sum V_i x_i$, we prove
$$
 2t\le\frac{\|g(X_+)\|+\|g(X_-)\|}{29}.\tag{1}
$$
After the same alignment, each retained point moves by at most $2t$ and the missing point by at most $9(2t)$. Stationary trials have $g=0$, so they coincide.

## Common midpoint

Use the boost notation from [the conformal calculation](README.md) and write $T_{\pm t}$ for boosts along a unit vector $v$. There are common retained points $A=(a_1,\ldots,a_{24})$ and missing points $p,q$ at the midpoint such that
$$
 X_+=T_t(A,p),\qquad X_-=T_{-t}(A,q).
$$
Indeed, a proper or improper orthogonal transformation followed by a boost describes every sphere Möbius transformation allowing reflection. Equivalently, compose a future Lorentz map on the left with an orthogonal alignment so the map is a pure boost. Then split its rapidity in half. Put $d=\|p-q\|$.

At each endpoint the derivative of the sum of the **retained** coordinates along $v$ is at least $24-8.54=15.46$. At distance $u$ from that endpoint the derivative is at least $15.46e^{-2u}$ by the formula for $1-\alpha_i^2$ in the conformal proof. Integrating from each end to the midpoint gives
$$
 15.46(1-e^{-2t})\le .034+
    v\cdot(T_{-t}q-T_t p)\le .034+d.\tag{2}
$$
Here each $v$-coordinate increases under a positive boost. The first right-hand side is at most $2.034$, whence $t<.071$. If $t=0$ the two missing points agree by the strictly invertible force law at the fixed anchor below. Assume $t>0$.

## Pulling the anchor equation back

At a midpoint tuple $Z=(z_j)$, for an index $i$ write $\pi_i=I-z_i z_i^T$ and
$$
 H_i(Z)=\sum_{j\ne i}\frac{\pi_i z_j}{r_{ij}^3},\quad
 e_{ij}=(z_j-z_i)/r_{ij},\quad
 D_j=\cosh t\pm(v\cdot z_j)\sinh t,\quad b_j=\sqrt{D_j/D_i}.
$$
Differentiate the transformed energy $\sum\sqrt{D_iD_j}/r_{ij}$ at $z_i$ and divide by $D_i$. Since $b_j-1=\pm\sinh t\,(v\cdot(z_j-z_i))/(D_i(1+b_j))$, one obtains
$$
 \left\|H_i(Z)\ \pm\ \frac{\sinh t}{2D_i}\pi_i M_i v\right\|
 =D_i^{-2}\|H_i(T_{\pm t} Z)\|,\qquad
 M_i=\sum_{j\ne i}\frac{ b_j I+2 e_{ij}e_{ij}^T/(1+b_j)}{r_{ij}}.\tag{3}
$$
The derivative of the boost on a tangent plane multiplies lengths by $1/D_i$, as follows by taking the coincident-point limit of the transformed chord formula. This gives the second inverse power after division by $D_i$.

For a known upper bound $T\ge t$ put $e=e^T$, $c=\cosh T$, $f=2/(1+e)$, $V=20.6e$. All midpoint potentials are at most $V$. Since $1/e\le b_j\le e$, the largest eigenvalue of $M_i$ is at most $A_0=(e+f)V$ by monotonicity of $b+2/(1+b)$ on this interval. In a unit direction $w\perp z_i$,
$$
 1-(w\cdot e_{ij})^2\ge(z_i\cdot e_{ij})^2=r_{ij}^2/4 .
$$
Thus $w^TM_i w\le B_0=A_0-144f/V$, using $\sum_{j\ne i}r_{ij}\ge24^2/V$. Since $0\preceq M_i\preceq A_0 I$, $\|\pi_i M_i\|_{\rm op}\le\sqrt{A_0 B_0}$.

For a sharper bound, first use the actual midpoint potential $v_i$ in place of its upper estimate $V$. Put $A_i=(e+f)v_i$ and $B_i=A_i-144f/v_i$. Since $M_i\succeq(v_i/e)I$, the scalar inequality on the interval $[v_i/e,A_i]$ gives
$$
 M_i^2\preceq(A_i+v_i/e)M_i-A_i(v_i/e)I.
$$
Testing this on unit tangent vectors and using $A_i B_i\le A_0B_0$ gives $\|\pi_iM_i\|_{\rm op}^2\le A_0B_0-144f/e$.

At the common anchor $a$, subtract (3) for the two midpoint tuples. All retained forces cancel. With $H_a(p)=\pi_a p/\|p-a\|^3$,
$$
 \|H_a(p)-H_a(q)\|\le \sqrt{A_0B_0-144f/e}\,\cosh t\,\sinh t .\tag{4}
$$
Here $D_{a,+}^{-1}+D_{a,-}^{-1}\le2\cosh t$ since the product of the two denominators is at least one.

## The inverse of a single charge

Put $r=\|p-a\|$, $s=\|q-a\|$. Both are below $.75e^{.071}<1$, and $rs\le .75^2 e c$ by multiplying the two endpoint bounds and using $D_{a,+}D_{a,-}\le c^2$. The polar angle at $a$ is $\theta(r)=2\arcsin(r/2)$ and the tangential force has length $h(r)=\sqrt{1-r^2/4}/r^2$, directed along the azimuth. Then
$$
 \|H_a(p)-H_a(q)\|\ge \frac{\|p-q\|}{(rs)^{3/2}} .\tag{5}
$$
For the radial difference, let $R=\max(r,s)$. The two positive factors of $h$ decrease, so
$$
 |h(r)-h(s)|\ge 2\sqrt{1-R^2/4}\,|r-s|/(rs)^{3/2}
 \ge |\theta(r)-\theta(s)|/(rs)^{3/2}.
$$
For the azimuthal term, $h(r)h(s)=\sin\theta(r)\sin\theta(s)/(rs)^3$. Expand the squared distances as the squared radial difference plus the product of radial lengths times the squared distance between azimuthal unit vectors. For the points the radial chord is bounded by the angular difference. These comparisons prove (5).

Combining (4) and (5) gives
$$
 \frac d{2t}\le .75^3(e c)^{3/2}\sqrt{A_0B_0-144f/e}\, c\,\frac{\sinh T}{2T} .
$$
All the constants below are verified with rational upper bounds on the exponential series. If $d/(2t)<D$, equation (2) implies $t(15.46(1-T)-D)<.017$.

| Starting $T$ | Bound $D$ | Next $T$ |
|---:|---:|---:|
| .071 | 10 | .004 |
| .004 | 8.1 | .0025 |
| .0025 | 7.57 | |

## Completing the comparison

At $T=.0025$, $V<20.66$ and $d<2tD$ for $D=7.57$. The two midpoint gradients at the missing points have norm below .163 by (3), since $.1 e^{2T}+A_0e\sinh(T)/2<.163$.

For $V_A(z)=\sum_i1/\|a_i-z\|$, the [endpoint identity](../alternatives/README.md) with only the missing point moving gives
$$
 (1+d^2/8)|V_A(p)-V_A(q)|\le .163d+\frac{d^3V}{2r_0^3},
 \qquad r_0=.58/e .
$$
Here both endpoint gradients are retained. For clarity, write $r_i=\|a_i-p\|$, $s_i=\|a_i-q\|$, $u=q-p$. Subtract the average of the two ambient gradients dotted with $u$ from the potential difference. The remainder on pair $i$ has absolute value at most $d^3/(2r_i^2s_i^2)$ as in the endpoint calculation, since $|s_i-r_i|\le d<.04<r_0\le\min(r_i,s_i)$. Sum using $\sum1/(r_i^2s_i^2)\le V/r_0^3$. The radial parts of the two gradients contribute $-(V_A(q)-V_A(p))d^2/8$ since $p\cdot u=-d^2/2$ and $q\cdot u=d^2/2$. This gives the stated factor on the left.

Write $m=(p+q)/2$, $r_i=\|a_i-p\|$, $s_i=\|a_i-q\|$ and $W_i=2/(r_i s_i(r_i+s_i))$. The difference of the two boost gradients at the midpoint equals
$$
 \left(\frac{V_A(p)+V_A(q)}4 I+
 \frac12\sum_i W_i(a_i-m)(a_i-m)^T\right)(p-q)
 +m(V_A(p)-V_A(q)).
$$
This follows by subtracting the pair contributions $(a_i+p)/(2r_i)$ and $(a_i+q)/(2s_i)$ and using $1/r_i-1/s_i=W_i(a_i-m)\cdot(p-q)$. Since $\|a_i-m\|\le(r_i+s_i)/2$, the operator norm of the matrix in parentheses is at most $V$. The gradient difference divided by $2t$ is therefore at most
$$D\left(V+.163+(2TD)^2 V/(2r_0^3)\right)<158.3.$$

Apply the uniform curvature lower bound $375/2$ on the two halves of the boost line. The directional derivative at the plus endpoint exceeds that of its midpoint tuple by at least $(375/2)t$, and at the minus endpoint it is smaller by at least that amount. Subtract and use the midpoint bound to obtain
$$
 (375/2-158.3)(2t)\le\|g(X_+)\|+\|g(X_-)\|.
$$
This proves (1). Each retained chord displacement is at most $2t$, and the missing point moves by at most $2t+d<9(2t)$. No energy equality, isolation hypothesis or local classification of the two trials was used.

## Forty-two parameters

Fix the ordered short edge by relabeling and delete its second endpoint. Stereographically project the 24 retained points from one of them. A plane similarity puts two other distinct labeled points at 0 and 1 while the projection point is at infinity. The other 21 complex coordinates specify the conformal class. Reflection can be allowed. The $21\cdot2=42$ real coordinates range over a bounded domain. If the three normalization points are $a,b,c$, mapped to $0,1,\infty$ in that order, the modulus of coordinate $z_i$ is $r_{ia}r_{bc}/(r_{ic}r_{ba})$ by the stereographic chord formula, hence less than 12 by separation. The same three labels must be used throughout the comparison.

In any trial representative of the retained points, the anchor equation gives an explicit missing point. Let $S$ be the sum of the tangential forces at the anchor from the other 23 retained points. Solve
$$
 r^2=\frac{2}{1/4+\sqrt{1/16+4\|S\|^2}},\qquad
 p=(1-r^2/2)a-r^3 S .
$$
It is a unit vector and has exactly the required cancelling force. The coarser inequalities at the start of this proof must be checked before using (1) on this trial. The trial need not be stationary at the missing point. When the checks succeed, the norm of the trial boost gradient divided by 29 encloses the unknown correcting rapidity of any stationary completion in the class. If the checks fail, a different trial representative may be needed. Uniqueness alone is not an exclusion. The continuous search over the shape domain is still open.


### Effectiveness of the inverse

In null coordinates $(u,w,v)$ with form $uv-\|w\|^2$ and plane coordinate $w/u$, a plane similarity $z\mapsto\lambda O z+c$ is induced by
$$
 (u,w,v)\mapsto (u/\lambda,\ Ow+cu/\lambda,\ \lambda v+2c\cdot Ow+\|c\|^2u/\lambda).
$$
This preserves the form by expansion. With rotations taking the pole to infinity it proves directly that identical normalized coordinates give the Lorentz relation required above. Conversely the coordinate domain can be used without choosing an orientation of the configuration in advance.

Choose the guaranteed **strictly** short edge. At the true completion every inequality on the trial is strict, by the better bounds in the prerequisites. The formula for the missing point is continuous near the true retained representative. A dense search in the three boost parameters must therefore reach admissible trials of arbitrarily small boost gradient whenever a true completion exists. Formula (1) determines the accuracy of the recovered configuration. The [bounded normalization](DOMAIN.md) further confines the boost to a ball of radius .58 in its spatial parameter. This is a uniform inverse estimate, without a claim that every shape admits a solution. Nonexistence for an individual shape can also be detected by exhausting the compact boost ball against closed necessary conditions, whenever no point of that ball satisfies them.

Run `python -B center/omit.py` and `python -B center/omitbox.py` after the [conformal and stopping comparisons](README.md). [omitbox.py](omitbox.py) verifies the trial hypotheses by direct outward intervals. In particular it checks the upper inertia bound by the three positive pivots of $8.54 I-X^TX$. It returns chord enclosures expanded by $2\rho$ on retained pairs and $10\rho$ on other pairs, with $\rho=\|g(X_{\rm trial})\|/29$. A return of `None` is inconclusive. The four examples use coordinate boxes of half-width $3\cdot10^{-6}$ around the reference shapes. Their inverse stereographic maps are chosen using the three reference labels before applying the anchor law. In each case the entire compatible box reaches the corresponding [Gram stopping predicate](../chartplus/BOXES.md).

## Stopping balls for entire regions of the shape space

Run `python -B center/neighborhood.py` for a larger comparison using the same ordered normalizations. In the table $a$ is the anchor at 0, $p$ is the deleted label, $b$ goes to 1 and $c$ is the pole. Labels start at zero and use the underlying order of [centers.py](../tube/centers.py). Each radius is in the Euclidean norm of the 21 complex differences, or equivalently the 42 real differences.

| Reference | $(a,p,b,c)$ | Sufficient radius | Consequence |
|---|---|---:|---|
| Candidate | $(1,6,16,20)$ | .00071 | Candidate orbit |
| 9050 | $(10,11,13,15)$ | .00056 | Impossible |
| 429 | $(5,6,2,18)$ | .00062 | Impossible |
| 6066 | $(2,8,12,15)$ | .00054 | Impossible |

The conclusion concerns a potential global minimizer completing the indicated shape with the designated short edge. Reordering the normalization labels requires recomputing the complex coordinates. All four balls include the corresponding full boxes of coordinate half-width .00008.

### Verification of a ball

Let $P$ denote the reference and $r_{ij}$ its chords. Inverse stereographic projection has Euclidean Lipschitz constant 2 by the chord formula. Undoing the normalization in the complex plane multiplies differences by $s=|\xi_b-\xi_a|$, where $\xi$ is the original stereographic image of the reference. For a parameter ball of radius $\delta$, the 21 varying retained points thus move by at most $R=2s\delta$ in joint Frobenius norm. Write $I$ for these 21 labels.

Construct the missing point by the exact anchor equation. Let $F_i$ be the norm of the tangential gradient at reference label $i$. The error in the required missing force relative to $H_a(p)$ at the reference is at most
$$
 \epsilon=F_a+2R\sqrt{\sum_{j\in I}(r_{aj}-R)^{-6}}.
$$
This follows by integrating the derivative of $x/\|x\|^3$ on straight segments and applying Cauchy–Schwarz. Its operator norm is $2/\|x\|^3$. The code inverts $h(r_{ap})-\epsilon$ to obtain an upper bound $r_*<.75$ for the new anchor chord. By (5) the new missing point moves by at most $D=(r_{ap}r_*)^{3/2}\epsilon$. Put $B=\sqrt{D^2+R^2}$. The change of the vector sum is bounded by $D+\sqrt{21}R$ and that of the inertia by $2\|P\|_{\rm op}B+B^2$ in Frobenius norm.

Write $\ell=D/\sqrt{1-D^2/4}$, an upper bound on the angular displacement at the missing point. Throughout this minor arc with the other trial points fixed, use $\rho_{ij}=r_{ij}-\ell-2R$ as lower chord bounds. The checker verifies the separation and all potential guards. The gradient at the missing point when only the other points have changed is at most
$$
 F_p+2R\sqrt{\sum_{j\in I}\rho_{pj}^{-6}} .
$$
To move the missing point as well, add $\ell$ times a uniform bound for the spherical Hessian norm. At the moving point $y$, each retained row $x$ contributes
$$
 \frac{3(x-ty)(x-ty)^T}{r^5}-\frac{t I_3}{r^3},\qquad t=x\cdot y,\quad r^2=2-2t.
$$
The restriction of this matrix to the tangent plane is the spherical Hessian. Interval evaluation on the whole arc and the maximum absolute row sum bound its norm. This checks the remaining guard.

For $L_i=V_i(P)/2+\sum_{j\ne i}\rho_{ij}^{-2}$, subtract the two boost gradients pair by pair. Each change of a reciprocal chord is bounded by the sum of the two displacement lengths divided by $\rho_{ij}^2$. Therefore the correcting rapidity in (1) is at most
$$
 \sigma=\frac{\|g(P)\|+L_p D+R\sqrt{\sum_{i\in I}L_i^2}}{29}.
$$
The distance after one common alignment is bounded by $B+\sqrt{24+9^2}\,\sigma$. The [checker](neighborhood.py) verifies this against the four unconditional [stereographic bounds](../chartplus/README.md).
