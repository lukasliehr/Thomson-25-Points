# Short separating cycles and the number of degree-four vertices

Let $G$ be **any** triangulation of the faces of the convex hull of a global minimizer, without new vertices. The [pair and edge bounds](../marked/README.md), [cofacial bound](../marked/EDGE_BOUND.md), [cover](../fan/README.md) and [four-connectivity](../valence/README.md) are used here. The upper degree test, the density tests and any graph enumeration can be omitted from this argument.

**Theorem.** A separating four-cycle has exactly one vertex on one side. A five-cycle has at most four vertices on one side. The degree-four vertices form an independent set of size at most seven.

All computations below are verified by `python separators/check.py` from the directory above this one. The five lists `cert*.json` contain signed integers in units of $10^{-11}$. The table gives strictly rounded-down lower bounds for the unordered energy under the indicated contrary hypotheses.

| Test | Contrary hypothesis | Lower bound |
|---|---|---:|
| 3 | Four-cycle with at least three vertices in each disk | 243.90223 |
| 2 | Four-cycle cutting off precisely two vertices on its smaller-area side | 243.81620 |
| 51 | Chordless five-cycle with at least five vertices on each side and mean angular length at most 1.12 | 243.83026 |
| 52 | Same, mean angular length at least 1.12 | 243.84376 |
| 8 | Eight selected independent vertices of degree four | 243.812809 |

The code tests a strict lower bound greater than $U=243.8127603$ in each case. The reference gives an upper bound smaller than $U$.

## 1. Geometric accounting

A simple cycle of $m$ edges separates the triangulated sphere into two disks. For a chordless cycle with $j$ interior vertices in one disk, Euler gives $2j+m-2$ triangles there. Exactly $m$ touch a boundary **edge**, since no triangle can contain two such edges. We use $I$ for the disk of smaller spherical area and $O$ for the other. The adjective 'smaller' in this definition has no bearing on the numbers of vertices.

Write $r$ for a boundary chord and $y(r)=2\arcsin(r/2)$ for its angular length. For $m=4,5$ we have

$$\tfrac12\operatorname{area}(I)\le\sum_{e\in\partial I} P(r_e). \tag{1}$$

For a quadrilateral take $P(r)=\tfrac12\arcsin(r^2/(4-r^2))$. To prove it, split along a shortest diagonal arc. For a triangle with two adjacent angular sides $a,b$ and included angle $\gamma$, the half-area is the absolute argument of $1+\tan(a/2)\tan(b/2)e^{i\gamma}$, by the solid angle formula. Here each angle is below $1.256$ and the product of half-angle tangents is below one. This bounds the half-area by $\arcsin(\tan(a/2)\tan(b/2))$. The arithmetic-geometric mean and convexity of arcsine bound this by the mean of the arcsines of the two squared tangents. The two triangle areas bound the smaller disk area even for a concave quadrilateral. Indeed the four vertices lie in an open hemisphere, so one can project gnomonically and take the absolute value of the signed sum.

For a pentagon with mean angular length $x$, the regular pentagon bounds the smaller area from above. Its half-area divided by five is
$$f(x)=\arcsin\big(\cos(\pi/5)/\cos(x/2)\big)-3\pi/10.$$
This follows by bisecting the central triangles into right spherical triangles. The relevant polygonal isoperimetric inequality is proved in [Isoperimetric inequality for non-Euclidean polygons](https://arxiv.org/abs/2409.06529). For clarity, the following argument also explains its use with a possibly nonconvex cycle.

* The perimeter is less than $2\pi$. For points $u,v$ halfway around the perimeter from one another, every point $z$ on the curve satisfies $d(u,z)+d(z,v)<\pi$, hence $(u+v)\cdot z>0$. In that open hemisphere the convex hull contains the smaller disk. Its perimeter cannot increase, by the triangle inequality for the arcs between consecutive extreme vertices. Their cyclic order follows, for example, by gnomonic projection and simplicity.
* Among convex polygons with at most five vertices and perimeter at most the given value, a maximum exists. Take a convergent subsequence of ordered vertex lists on the compact sphere, allowing vertices to coalesce. The limiting curve remains in an open hemisphere by the same perimeter argument, so area is continuous there. Remove coincident and collinear corners. A positive maximum uses all five vertices and the full perimeter. Moving a side midpoint slightly outwards gains area to first order while costing only second order in perimeter. Any such extra perimeter can be saved by moving an existing strict corner slightly towards its two neighbours along the angle bisector, which decreases perimeter to first order. If perimeter is slack an outward perturbation already suffices.
* At a strict maximum the gradients of area and perimeter are proportional with a common multiplier. At one vertex let the unit tangents towards its two neighbours be $u,v$, and the adjacent side lengths $a,b$. The perimeter gradient is $-u-v$. Up to orientation the area gradient is the tangent-plane quarter-turn of $\tan(a/2)u-\tan(b/2)v$. To see this, moving the vertex by a short tangent vector adds the two signed thin triangles on the incident sides. The half-area argument formula in the preceding paragraph gives their first variations. Proportionality forces equality of the adjacent sides by dotting with $u+v$ before the quarter-turn. The absolute multiplier then equals $\tan(a/2)\tan(\angle(u,v)/2)$, forcing equal corner angles. The polygon is regular, since advancing each frame along an edge and turning to the next edge repeats the same rotation, and convexity fixes the winding to one.

The checker verifies $0.58<y(r)<1.256<2\pi/5$. On this interval $f$ is convex, by composition of positive increasing convex functions. On each of $[.58,1.12]$ and $[1.12,1.256]$ form the **secant** $l$ of $f$. In that case put $P(r)=l(y(r))$. Since the sum of an affine function depends only on the mean, (1) follows when **the mean** lies in the band, even if individual sides lie outside it. The two secants are the only distinction in the geometry of tests 51 and 52.

## 2. A face inequality with four types

For a chord triangle denote its half spherical area by $T$. For the side $a$ let $c_a$ be the cosine of the opposite **Euclidean** angle. The [triangle formulas and opposite-angle sign](../marked/DENSITY.md) give $\sum_f T=2\pi$ and $c_a+c'_a\ge0$ across a common edge. For a nonnegative vector $h$ let $H(r)=\sum_{l=1}^L h_l P_l(1-r^2/2)$ in Legendre polynomials, and put $g(r)=(1/r-H(r))/2$. The nonedge test is $2g(r)>c_n$ on $[.925,2]$. Here and below a strict inequality proved on a closed interval can be applied on any smaller interval.

Assign each face a type $i$ and each edge a class $d$. With nonnegative piecewise linear functions $p_d$ we test

$$
\sum_{a\in f}\left[g(a)-p_{d(a)}(a)c_a-\tau_{f,a}(a)\right]
\ >\ C_i+\lambda T
  +\mu\left[\tfrac12\sum_{a\in f\cap\partial I}P(a)
  -\mathbf1_{f\subset I}T\right]+\nu\,A_f .
\tag{2}
$$

The transfers $\tau$ have opposite signs at the two ends of each dual edge. Here $A_f$ is a sum of spherical angles at designated vertices in the face. In tests 3, 51, 52 this term is zero. We require $\mu\ge0$. Every edge is used twice. Thus (1) ensures the total term with $\mu$ is nonnegative. The $p_d$ terms subtracted on the left have nonnegative total. Adding the nonedge bounds and applying the Legendre addition formula gives

$$ E > 231 c_n-\tfrac{25}2\sum_l h_l+\sum_i N_i C_i+2\pi\lambda+\nu\sum_f A_f . \tag{3}$$

In tests 3, 51 and 52 the four face types in order are ordinary inside, ordinary outside, boundary-touching inside and boundary-touching outside. The edge classes 0, 1, 2 are internal to $I$, internal to $O$, and on their common boundary. The last spline in the data is a transfer on boundary edges with sign $+$ inside. No other transfers occur. The multiplicities at the smallest excluded inside count are $(4,34,4,4)$ for $m=4$ and $(8,28,5,5)$ for $m=5$. The checker compares $C_0>C_1$, so adding more vertices to the inside only increases the right hand side of (3).

### The two-interior-vertex quadrilateral

A separating four-cycle is chordless since all triangles are facial. The inside has seven nonboundary edges. The sum of the two interior degrees is seven plus the number of edges between the two vertices. Thus the interior vertices $x,y$ are adjacent and both have degree four. They share exactly two neighbours $u,w$ on the boundary, one per face at $xy$. The other two boundary vertices $v,z$ are each attached to just one interior vertex, since the four triangles touching boundary edges must have an interior vertex, and there are six spokes. In cyclic order the boundary is $u,v,w,z$. Put $A_f$ equal to the sum of the spherical angles at $x,y$ in $f$, so $\sum A_f=4\pi$.

The table describes test 2. A triangle's three edges in the checker are ordered opposite its three corners.

| Type | Edges by class | Transfer signs | Multiplicity |
|---|---|---|---:|
| Interior triangle on $xy$ | 1,1,0 | $+,+,0$ | 2 |
| Interior triangle touching boundary | 2,1,3 | $0,-,+$ | 4 |
| Ordinary exterior | 4,4,4 | $0,0,0$ | 36 |
| Exterior triangle touching boundary | 4,4,3 | $0,0,-$ | 4 |

Class 0 is $xy$, class 1 consists of the spokes to shared neighbours, and class 2 consists of the two remaining spokes. Class 3 is the boundary, and class 4 consists of all other edges. Transfers on classes 1 and 3 use the last two splines in this order.

An adjacent pair of degree-four vertices would itself produce this disk. The two stars have exactly two common neighbours and their other neighbours are distinct because additional common neighbours of an edge give separating triangles. Their union is a disk with four boundary vertices and two interior vertices. This proves independence. A five-cycle with a diagonal has a side consisting of a facial triangle and the small side of a four-cycle, or the complementary side is already that small. In either case one side has at most one vertex. Thus bounding the two sides of **chordless** pentagons suffices.

## 3. Eight chosen vertices

Suppose there are at least eight degree-four vertices and color any eight of them dark. They are independent. Of the 69 edges, 32 are mixed and 37 are light-light. Among nonedges the light-light, mixed and dark-dark counts are $99,104,28$. There are 32 faces with exactly one dark corner and 14 with none.

In test 8 each degree $l=1,\ldots,13$ now has three coefficients $m_{0l},m_{1l},m_{2l}$, for light-light, mixed and dark-dark pairs. The $2\times2$ matrix with these two diagonal entries $m_{0l},m_{2l}$ and off-diagonal $m_{1l}$ is checked positive semidefinite. Lift the matrix to all labels by repeating rows and columns according to the colors. The addition formula applied to each column of a Gram factor gives the same energy bound with diagonal loss
$\sum_l (17m_{0l}+8m_{2l})/2$.
Each nonedge class has its own $c_n$. Use (2) with the appropriate class coefficients, zero transfers, $\mu=0$ and $A_f$ the angle at the dark corner if present. Then $\sum_f A_f=16\pi$. The ordinary face uses edges $(0,0,0)$ and the other type uses $(1,1,0)$. This proves the claimed upper bound seven without assuming that light vertices have degree at least five.

## 4. Replay details

The first coefficients in each scalar file are $h_1,\ldots,h_L,c_n,C_0,\ldots,C_3,\lambda,\mu$, with $L=9$ for 3, 51, 52 and $L=13$ for 2. Test 2 adds $\nu$. Test 8 has the three length-13 vectors, three nonedge bounds, two face constants, $\lambda,\nu$. The rest of each list gives in order the edge-class splines followed by the transfers. Each spline has six knots starting at $.80$ with step $.08$ for 3, 51, 52, or ten knots from $.72$ with step $.05$ for 2, 8. At one more step on either side its value is zero and it vanishes beyond those knots.

The checker partitions each chord interval $[.5838,1.175]$ at the knots. It uses symmetry only between edges with the same role. The test for circumradius at most $.607$ and the area and cosine derivatives are those of [the density verifier](../marked/DENSITY.md). To include the angle terms let $s_3=\arcsin((a^2+b^2-c^2)/(ab\sqrt{4-c^2}))$. By [the angle identities](../graphs/README.md) the two possible nonzero forms of $A_f$ are $\pi/2+T+s_3$ (first two corners) and $\pi/2+T-s_3$ (last corner). With $\Delta$ the triangle Gram determinant,

$$
 \partial_a s_3=\frac{a^2+c^2-b^2}{2a\sqrt\Delta},\qquad
 \partial_b s_3=\frac{b^2+c^2-a^2}{2b\sqrt\Delta},\qquad
 \partial_c s_3=\partial_c T-\frac c{\sqrt\Delta}.
$$

The inequality is checked at each box center with interval gradient times centered displacements. The arithmetic uses exact rationals for coefficients and Arb with 96-bit precision for enclosures. Subdivision heuristics affect only the choice of which coordinate to bisect. An inconclusive depth limit causes rejection. All five tests together need fewer than 100,000 accepted triangle boxes.
