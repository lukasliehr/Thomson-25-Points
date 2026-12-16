# Excluding near competitors by an endpoint identity

The [coordinate experiment](../graphs/coordinates.csv) repeatedly approached points with energies just above the proposed minimum. Three of the closest are particularly useful test cases for a global verifier. Symmetric numerical minimization can stay at a saddle. A small gradient by itself cannot distinguish it from a minimum.

The following statements are rigorous subject to the supplied calculations and the argument below. Run `python alternatives/verify.py`. The inputs are rounded stereographic centers $P$, in the same convention as [the local proof](../local/README.md), with integer denominator $10^{12}$. The labels identify the starting experiment. They impose no graph or symmetry hypothesis, and a released configuration can cross into another triangulation.

| Center label | Energy of the critical point, truncated to 10 places | Negative directions modulo rotations | Exclusion radius $\rho$ |
|---|---:|---:|---:|
| 9050 | 243.8128669742 | 1 | .015 |
| 429 | 243.8137028039 | 1 | .031 |
| 6066 | 243.8153710149 | 2 | .042 |
| 443 | 243.8418124616 | 1 | .082 |

There is a critical orbit near each center with the stated energy and index. No stationary configuration within aligned tuple distance $\rho$ of that center can have energy at most $U=243.8127603$. Arbitrary label matching and orthogonal transformations are allowed. The exclusion works even without proving that the central critical point exists.

## Identification

Use the chart, tangent frame, rotation matrix $R$, and chart energy $F$ of [the local proof](../local/README.md). Work in all 50 coordinates on $J(t)=F(t)+\|R^Tt\|^2/2$. The computation verifies $\|DJ(0)\|<10^{-9}$, minimum chord above $.667$, and $8I<P^TP<16I$. It checks the signs of the pivots of $H\pm .01I$, for $H=D^2J(0)$. Both have the indicated negative index and all pivots are nonzero. Thus $H$ has inverse norm at most 100. The [third derivative bound](../local/README.md#hessian-control-near-zero) holds since the pair distances stay above $2/3$ for $\|t\|\le10^{-6}$. The map $t\mapsto t-H^{-1}DJ(t)$ has Lipschitz constant at most $.288$ on that ball and moves zero by less than $10^{-7}$. It maps the ball into itself and gives a unique zero of $DJ$ there, without changing Hessian inertia.

The derivative of the gauge $R^Tt=\sum p_i\times x_i(t)$ in the three rotation directions at zero is $25I-P^TP>9I$. At another point of the ball its operator norm difference is at most $\sum_i |x_i-p_i|\le10\cdot10^{-6}$ by differentiating an infinitesimal rotation. Hence the rotation directions give an invertible gauge derivative. Since $F$ is constant along each rotation orbit, $DJ=0$ forces $R^Tt=0$ and $DF=0$. At this point the Hessian of $F$ annihilates the orbit tangents. Use their direct sum with $\ker R^T$. The added gauge term is positive definite on the orbit tangents and zero on the kernel, proving the claimed index on the quotient. To check the energies, the trapezoid estimate on $u\mapsto DF(ut)\cdot t$ has error at most $2880\|t\|^3/12$. Therefore the energy difference from the center is less than $10^{-11}$, the allowance in the checker.

## Stationary exclusion without a Hessian sign

This identity applies at an arbitrary reference $P$. Let $X$ be stationary and $u_i=x_i-p_i$, $D=\|u\|_2$. For a pair put
$r=|p_i-p_j|$, $s=|x_i-x_j|$, $d=s-r$, $w=|u_i-u_j|$.
Write $g$ for the spherical gradient at $P$ in ambient coordinates. Direct subtraction gives

$$
 E(X)-E(P)
 = \tfrac12\langle g,u\rangle+
 \sum_{i<j}\left[
 \frac{d}{8rs}(|u_i|^2+|u_j|^2)
 +\frac{d\big[(s^2+3rs+r^2)d^2-(s^2+rs+r^2)w^2\big]}{4r^3s^3}
 \right].
$$

Indeed subtract the average of the two ambient gradients dotted with the displacement from each pair difference. Expanding the dot products gives the last term. The radial part of the ambient gradient at $p_i$ is $-p_i\sum_{j\ne i}1/(2r_{ij})$. Use $p_i\cdot u_i=-|u_i|^2/2$ and $x_i\cdot u_i=|u_i|^2/2$, and the remaining tangent contribution at $X$ vanishes. This cancellation avoids estimating a nearly singular Hessian on the full exclusion ball.

For $D\le\rho$ put $s_0=r-1.415\rho$. The checker ensures $s_0>r/2$, so $1/2<s/r<2$. The last term has absolute value at most $w^3/(2r^2s^2)$. In fact $|d|\le w$ and for $0\le y\le1$ the polynomial $Ky^3-Ly$ with $L=s^2+rs+r^2$, $K=L+2rs$ has maximum $2rs$ and negative part at most $2L/(3\sqrt3)<2rs$, since $L/(rs)\le3.5$. Take $y=|d|/w$, treating $w=0$ separately.

For weights $1/(r s_0)^2$ form the graph Laplacian on all pairs and bound its largest eigenvalue by $b$ using positive pivots. Bound the largest row sum with weights $1/(r s_0)$ by $c$. Since $w\le1.415D$, the exact inequality above implies

$$ E(X)\ge E(P)-\tfrac12 10^{-9}\rho
       -1.415\left(\tfrac b2+\tfrac c8\right)\rho^3>U. $$

This test costs one 25-by-25 positive definiteness calculation per radius. The script also verifies the central derivatives and inertia. For a box with a matched labeling, the [Gram alignment calculation](../local/BASIN.md) with $P^TP>8I$ gives a convenient sufficient trigger
$\sqrt{2\sum_{i<j}(x_i\cdot x_j-p_i\cdot p_j)^2}\le (4-\rho)\rho$. The preliminary bound $2D\le\|XX^T-PP^T\|_F$ puts $D$ in the range where $(4-D)D$ increases.

## The closest saddle and the candidate have the same triangulation

Run `python alternatives/branch.py` after the preceding checks. The configuration from trial 9050, after releasing its graph constraint, is the closest saddle in **energy** among the four references. The following distinction matters in a global enumeration. Labels in this table are those of row 430 of [the triangulation list](../graphs/fullerenes.txt), starting at zero. Both diagonals of either quadrilateral give this same row after the explicit permutations in the checker.

| Quantity | Candidate | Saddle from 9050 |
|---|---:|---:|
| Additional edge introduced by triangulation | 22,23 | 3,11 |
| Chord on 22,23 | $(1.003,1.004)$ | $(.918,.919)$ |
| Chord on 3,11 | $(.910,.912)$ | $(.993,.994)$ |
| Hull edges joining two degree-five vertices | 15 | 14 |

The two **hull graphs** cannot be isomorphic. Both have 44 triangles and one quadrilateral. In both, every hull edge is shorter than .919 and every other pair is longer than .990. Thus the guaranteed exposed-edge threshold .925 distinguishes the two in their neighbourhoods. In contrast, the triangulation itself has trivial automorphism group. Four rounds of coloring by the current color and the sorted colors of all neighbors, starting with degree, leave singletons. This proves there is a unique matching once the diagonal is chosen.

Here are the additional proof steps for exact coplanarity at the saddle. The checker constructs the Householder reflection normal to the central difference of points 20 and 21 and checks that after the indicated permutation it moves the reference tuple by less than $10^{-9}$. The contraction proof gives chart norm at most $10^{-7}/(1-.288)$ and hence tuple distance below $3\cdot10^{-7}$ for the exact point. The reflected and permuted critical configuration therefore has an aligned representative in the chart ball of radius $10^{-6}$. In the optimal alignment $R^Tt=0$ by the rotation derivative. Both are zeros of $DJ$ in that ball, and coincide. Thus the permutation acts by an exact orthogonal transformation at the critical point. It fixes two independent vectors and interchanges points 20 and 21, so it is a reflection. The segments of the two interchanged pairs $(20,21),(23,24)$ are parallel, giving coplanarity.

For both reference boxes the checker tests strict supporting planes for 44 triples and the extra coplanar quadruple. The resulting 46 triangles after one diagonal exhaust the boundary by Euler. The edges of the triangles identify the four true sides of the quadrilateral. All interval comparisons use a coordinate width $10^{-6}$ around the references. The permutation and length checks need no assumption on a hypothetical global minimizer.
