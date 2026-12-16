# A reusable transfer inequality with 165 face entries

## Purpose

This is the first energy test in [the enumeration](../engine/README.md). Two short integer tables work for every graph. They require no witness matrices for individual graphs. The continuous interval calculation is performed once. A proposed labeling of a graph is tested by adding one integer constant, 25 vertex entries, and 46 face entries. A failed search keeps the graph.

To verify both tables run `python -B bulk/verify.py`. The two JSON files are the only numerical inputs. The checker uses python-flint and the polynomial functions in [density.py](../marked/density.py). The result requires the [separation and nonedge bounds](../marked/README.md), [cofacial bound](../marked/EDGE_BOUND.md) and [support bound](../fan/README.md). There is no assumption on the symmetry group.

## The inequality

Let $r_{ij}=|x_i-x_j|$, $t_{ij}=1-r_{ij}^2/2$ and let $G$ be a triangulation of the hull. Give each vertex **any** label $z_i\in\{0,1,2\}$. This is a choice in the proof, with repetitions allowed and no relation required between the colors at adjacent vertices. Write $H(r)=\sum_{l=1}^{13} h_l P_l(1-r^2/2)$ and $g(r)=(1/r-H(r))/2$. Verify

* $h_l\ge0$ and $2g(r)>c$ for $.925\le r\le 2$,
* $B\le231c-25\sum_l h_l/2$ and $V_i<2\pi\lambda_i$ for each of the three colors.

Every nonedge meets the first interval. By the addition formula, $\sum_{i<j} H(r_{ij})\ge-25\sum h_l/2$. This gives the contribution $B$ and leaves exactly one copy of $g$ for each side of each triangle.

Let $i$ be a corner of face $ijk$, $i'$ the third vertex of the other triangle on $jk$, $a$ the chord of $jk$, and $b,c'$ the other two chords in cyclic order. Set

$$ C_i=\frac{b^2+c'^2-a^2}{2bc'},\quad s_i=\arcsin\frac{2C_i}{\sqrt{4-a^2}},\quad \alpha_i=s_j+s_k . $$

Here $\alpha_i$ is the spherical angle and $C_i$ is the cosine of the opposite plane angle. The [stereographic formula](../graphs/README.md) and [supporting-plane sign](../marked/DENSITY.md) give the angle identity and $C_i+C_{i'}\ge0$ for the two faces on the edge.

Each unordered pair of colors $u,v$ has a nonnegative function $p_{uv}(a)$ and an arbitrary cubic
$W_{uv}(a)=(a-.75)(w_1+(a-.75)(w_2+(a-.75)w_3))$.
The function $p$ linearly interpolates six values at $.78,.86,.94,1.02,1.10,1.18$, with one additional zero knot at either end and zero outside that support. All these coefficients, the $h_l$, $\lambda_i$ and $c$ are integers in units $10^{-12}$. Unordered pairs are indexed in lexicographic order, including equal pairs.

The price for one face is a lower bound for

$$
\sum_{i\text{ cyclic}}\left[
g(a)-p_{z_j z_k}(a) C_i
-(\lambda_{z_j}+\lambda_{z_k})s_i
-\operatorname{sgn}(z_i-z_{i'}) W_{z_i z_{i'}}(a)\right].\tag{1}
$$

The last term transfers cost between neighbouring faces. Across an edge the sign reverses and the function and length stay the same. The sum of transfers is zero. The $pC$ terms subtracted have nonnegative total. The angular terms subtracted total $2\pi\sum_i\lambda_{z_i}$, since each vertex has a complete oriented star. Consequently

$$E>B+\sum_i V_{z_i}+\sum_f T_f.$$

The corner states are the nine integers $3z_i+z_{i'}$. Sorting three states gives $\binom{11}3=165$ possibilities. Compute $T_f$ by looking up the sorted triple in lexicographic order. The table stores $B,V,T$ in units $10^{-10}$. The C++ header subtracts $2438127603000$ from the integer $B$ in these units before any graph work. The native scan only removes a graph on a **strictly positive** integer sum. The second pass can equivalently use a nonnegative sum because the scalar inequality above is strict.

This construction prices both ends of a shared edge while keeping the continuous part of each check three-dimensional. It also permits testing a non-degree labeling of a graph without ever enumerating all colorings.

## Interval proof

For every face type, [verify.py](verify.py) partitions chord intervals $[.5838,1.175]$ at the knots. It orders two sides only if both entire corner states agree. Set $A=a^2,B'=b^2,C=c'^2$ and
$D_q=2(AB'+B'C+CA)-A^2-B'^2-C^2-qAB'C$.
A negative upper bound for $D_{1/.607^2}$ eliminates a box. Otherwise subdivide until $D_1>0$ throughout. All derivatives along any line segment in a surviving box are then valid. For the weighted angular terms use

$$
\sqrt{D_1}\partial_a\sum s_i=\frac{a(B'+C-A)}{4-A},\quad
\sqrt{D_1}\partial_a s_j=\frac{A+B'-C}{a},\quad
\sqrt{D_1}\partial_a s_k=\frac{A+C-B'}{a}.
$$

Combining the common angular coefficient before doing interval arithmetic reduces cancellation. The derivative numerator of $g$ over $2a^2$ is the polynomial $-1-a^2 H'(a)$. Enclose it on each segment with exact rational Taylor coefficients. Check (1) at the center plus the interval gradient times centered displacements, using 96-bit Arb. Every subdivision takes both children. The variable choice may use floating point, but it never accepts a box. An inconclusive depth limit causes rejection.

The default **strict** check passed on 461,728 and 449,014 terminal boxes. The two tables have fewer than 6 kB of data together. The optional update flag on the internal Python function is used only in discovery. It lowers face prices when sampled proposals fail. Neither the command-line verifier nor the header generator enables it.

## Search and scoring

The [native evaluator](labels.cpp) indexes each of the six vertex occurrences of an oriented face with successive powers of three. Its even positions are the opposite vertices, its odd positions are the corners. The exponent updates for repeated occurrences are combined. [judge.cpp](../engine/judge.cpp) first tries a fixed labeling based on degrees. It then tries up to five starts and iterated single-vertex improvements with both tables. The last score is recalculated from scratch before any rejection. The objective can have several local optima, so starting from a different labeling of the graph may give additional exclusions.

The discovery programs fit a linear program in $h,\lambda,p,W$ and one independent lower bound per face state. Chord grids and separation of the most violated triangle for each state keep it small. Alternate the fit with changes of the labels on the training graphs. The first table used the first update of the three-label fit, the second emphasized the smaller residual set. The stored numbers and checks are independent of this discovery path. A separate [positive matrix extension](../stronger/README.md) prices pairs differently by color and is useful on the much smaller remaining list.

The optional command `python -B bulk/discover.py new-directory` uses the 4,317-row [training sample](learning.xz) and the search dependencies. It regenerated both stored tables exactly on the test machine. This is separate from checking the two final tables. Only the latter is needed to validate a new census.
