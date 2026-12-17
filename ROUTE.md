# A route to a small computer-assisted proof for 25 charges

> **Earlier checkpoint.** For the latest counts, bounds and open cases, see the [research handoff](HANDOFF.md). The [69-map theorem](RESULTS.md) is an intermediate stage. The mathematical arguments leading to the 1,038-map checkpoint remain in use.

## Where this route now stands

The [current reduction and remaining work](PROGRESS.md) supersede the pilot estimates below. The full graph generation and energy tests reduced the problem to 1,038 explicit embedded triangulations. The [short graph](link/README.md) is now known to be two-connected. The [two-state elimination](patterns/README.md) provides a way of enforcing common edge decisions across neighboring faces.

The critical task is to localize all stationary competitors on each of the remaining triangulations. Two distinct stationary orbits with energy difference only about $.00010667546$ yield the **same** labelled triangulation, whose automorphism group is trivial. They differ in which edge flattens. Recognizing that triangulation leaves a substantial analytic problem. The original methods and proposed tests below explain the starting point and the comparisons with 15 and 16.

## What carried over from 15 and 16

I used the [15-point standalone argument](https://github.com/lukasliehr/Thomson-15-Points/blob/dfd99ebf0dd46cd001c20d7a79033d0934b56c69/Certificates/Reference/reduction/twelve/README.md), its [map construction](https://github.com/lukasliehr/Thomson-15-Points/blob/dfd99ebf0dd46cd001c20d7a79033d0934b56c69/Certificates/Reference/reduction/twelve/PROOF.md), the [16-point standalone proof](https://github.com/lukasliehr/Thomson-16-Points/blob/094168ed9815742b62607a49b38f8a9c9fc9f3be/Certificates/Reference/smaller/PROOF.md) and its [verification inventory](https://github.com/lukasliehr/Thomson-16-Points/blob/094168ed9815742b62607a49b38f8a9c9fc9f3be/Certificates/Reference/smaller/README.md). The mathematical details of the kernels are particularly clear in the [15-point analysis](https://github.com/lukasliehr/Thomson-15-Points/blob/dfd99ebf0dd46cd001c20d7a79033d0934b56c69/AnalyticArguments/analytic_arguments.tex) and [16-point analysis](https://github.com/lukasliehr/Thomson-16-Points/blob/094168ed9815742b62607a49b38f8a9c9fc9f3be/AnalyticArguments/analytic_arguments.tex). Counts below are from the standalone replays. I inspected the arguments and records rather than rebuilding those older proofs.

| Feature | 15 | 16 |
|---|---:|---:|
| Contact condition on inner product | $\ge .2$ | $\ge .3$ |
| Upper product from stationarity | .701 | .717 |
| Product gap if no common contact | $[-.36,.555]$ | $[-.15,.5]$ |
| Allowed contact degrees | 4–6 | 4–6 |
| Complete graph list after the principal cuts | 250,732 | 53,790 |
| Graphs held for specialized treatment | 7 | 25 |
| Zonal leaves in the standalone replay | 9,096,161 | 263,418 |

The decisive move is to assume a **global minimizer** exists at or below an explicit upper bound. This buys exact equations, including

$$\sum_{j\ne i}\frac{x_j-t_{ij}x_i}{r_{ij}^3}=0,\qquad t_{ij}=x_i\cdot x_j,\quad r_{ij}=|x_i-x_j|.$$

Mark two points and add a multiple of their force equations along the opening of the pair. For the other points use a Legendre minorant. Retaining its positive squares and completing them against a function of the two marks gives a test on one triple, including the unknown marked length. A single-variable exclusion alone misses this information. For multiple classes, project onto the plane normal to a root and square sums of weighted circular harmonics. Their expansions are three-variable inequalities. Count incidences exactly when summing. The resulting inequalities certify restrictions on links, connectivity, or edge and triangle counts before the graph is known.

At 15 the map proof accommodated crossings by postponing some diagonals. At 16 a geometric four-clique inequality coupled to a stationary energy bound allowed a planar route. Both proofs assign matrices of harmonic weights to labels once the graph has fixed different distance intervals. A branch is discarded only after a lower bound with verified signs and multiplicities. Only the hard cells get specialized three-point bounds. The last step penalizes squared Gram errors, aligns the resulting tuple and uses positivity after removing rotations. Symmetry is deduced after uniqueness. The 15-point standalone replay spent **6,945,117** of its zonal leaves on the candidate graph. This is why the candidate cell is an early feasibility test here.

## The new global reductions

Let $P$ denote the [rational center](local/center.txt) and $X_*$ its certified nearby minimum. Work with $U=243.812760299>E(P)$. A minimum exists on the compact set of configurations with all distances at least $1/U$, since leaving it already costs more than $U$. It is a stationary point on the unconstrained product of spheres. These facts apply without any assumption about symmetry or topology.

The following implications form the completed part of the proof.

1. [Two marked points](marked/README.md) give $r>.5838$. Failure of exposure for a short segment forces a pair of opposing witnesses. Giving those two a separate price in the harmonic inequality proves that **every** $r\le .925$ is an exposed edge. A shift in the [support normal](marked/EDGE_BOUND.md) gives $r<1.175$ on every face, including diagonals.
2. A [polar shift](fan/README.md) gives $\max_i x_i\cdot n>.795$ for every unit $n$. Thus the origin is strictly inside the hull. Triangulate each polygonal facet by any noncrossing diagonals. Radial projection gives a sphere triangulation with exactly 69 edges and 46 faces. All chord triangles have circumradius below .607. The weak Delaunay sign is valid at a flat diagonal.
3. At a hypothetical degree-three hull vertex, the three neighbouring empty caps can be used **simultaneously**. The projections of their normals give six incidence angles with a bound on the sum of their cosines. An affine estimate of the three cross terms and a scalar square reduce the test to [eight one-variable inequalities](valence/README.md), 73 Bernstein intervals in all. A triangle area estimate then proves four-connectivity. At the opposite extreme a [fan estimate](fan/README.md) bounds interference of several empty-cap shifts and rules out degree nine or more.
4. Instead of pricing each global graph, mark a short cycle, use Euler on the two disks, and charge spherical area to the boundary. All other faces use one of a few types. For a pentagon only the **mean** boundary angle needs splitting, at 1.12 radians. [These tests](separators/README.md) force every separating four-cycle to cut off one vertex, and every five-cycle to have at most four interior vertices on one side. The degree-four vertices are independent. Coloring any eight of them and using a two-class positive kernel proves there are at most seven.
5. The [long-edge budgets](marked/DENSITY.md) at $.925,1,1.05,1.10,1.15$ are respectively $13,10,6,4,2$. Every vertex must have another vertex at graph distance at least three. In particular its neighbours satisfy the [exact two-ring formula](census/README.md)
   $$6\le\sum_{u\sim v}(d_u-4)=|\{w:\operatorname{dist}_G(v,w)=2\}|\le23-d_v.$$
   Always impose $2n_4+n_5-n_7-2n_8=12$ and $\sum n_i=25$. If $n_4=0$, the quadrilateral result eliminates every separating four-cycle, so this subclass is five-connected. With $n_4>0$, start at a degree-four vertex.

These results justify the Delaunay choice. After the original pilot we proved [two-connectivity and the polygon budget](link/README.md) at the strict .925 threshold. Completing it by the hull supplies an exact face count, orientations, signed constraints across edges and the ability to talk about disks even with a quadrilateral present.

## What to try first on the remaining cells

### 1. Force the two weak edges on triangulation 430 into separate branches

The [independent matching check](alternatives/README.md#the-closest-saddle-and-the-candidate-have-the-same-triangulation) puts both triangulations of the candidate and both of the closest certified saddle into the labelling of [row 430](graphs/fullerenes.txt). Let $a=r_{22,23}$ and $b=r_{3,11}$.

| Orbit | $a$ | $b$ |
|---|---:|---:|
| Candidate | $(1.003,1.004)$ | $(.910,.912)$ |
| Higher saddle | $(.918,.919)$ | $(.993,.994)$ |

Start with **all four** closed boxes cut by $a=.925$ and $b=.925$. The table indicates which two boxes have known centers. The other boxes require exclusions too. A diagonal of a nonsimplicial facet can exceed .925, and an exposed edge can also exceed .925. A long edge is not automatically a diagonal.

On the candidate side optimize a bound on
$$ E(Y)-\eta\sum_{ij\in\mathcal E(P)}(t_{ij}(Y)-t_{ij}(P))^2\ge L . $$
A verified $L\ge U-9\cdot10^{-5}\eta$ with $\eta>0$ immediately completes that box by [the edge stopping theorem](local/EDGES.md). For example $\eta=10^{-3}$ asks for $L\ge243.812760209$. This is a target, **not an established lower bound**. Alternatively use all 300 products with threshold $.0036$, or demonstrate directly that all 68 reference edge chords have error at most $1/800$. The larger certified tuple radius $.021$ uses the two soft Hessian directions, the exact vanishing of the cubic term on their span, and a bound on the hard directions. It does not impose mirror symmetry on competitors.

On the other side use the [stationary endpoint identity](alternatives/README.md). For a near critical reference $Q$ the energy difference to another stationary tuple has an error of order $\|Y-Q\|^3$ plus a small linear gradient term. It gives rigorous exclusion balls even around saddles. For any one of the four supplied references, the squared Gram stopping test there can itself be targeted by a penalty. A 9050 reference box of aligned radius .015 closes even though it contains an exact stationary configuration. The four certificates are not a classification of stationary points.

For the other graphs prioritize 8400, 429, 6066 and 427. The [labelled scan](graphs/margins.csv) put 8400 below even 430 in the relaxation. [Coordinate fitting](graphs/coordinates.csv) finds a near-boundary trial on 8400. The trial with the boundary penalty removed leads near 429. Use shared *geometric* boxes across graph changes when a diagonal flips. For a shared box transport all inequalities by a checked permutation. Never identify two cells just because the optimizer found close energy values.

### 2. Strengthen the lower bound without raising the dimension of every test

The [implemented graph bound](graphs/README.md) combines a matrix-valued Legendre inequality with signed prices for spherical angle closure, the opposite-angle sign, and cancellation between the two occurrences of an edge. On the bulk it needs only one-variable and three-variable estimates. The [patch version](patches/README.md) has the same verification dimensions, and covers every completion of the indicated closed stars.

An additional inexpensive constraint uses the two triangles on a common edge $ij$. Write $a=r_{ij}, b=r_{ik}, c=r_{jk}$ on one side, with $l$ the opposite vertex on the other side. In the orthonormal frame of the sum, difference and cross product of $x_i,x_j$, the component of $x_k$ on the sum axis is
$$ B_k=\frac{4-b^2-c^2}{2\sqrt{4-a^2}},\qquad
 H_k=\frac{\sqrt{4b^2c^2-(b^2+c^2-a^2)^2-a^2 b^2 c^2}}{a\sqrt{4-a^2}} $$
is the magnitude on the normal axis. The normal components of $k,l$ have opposite signs. Projecting the difference and the sum gives
$$ r_{kl}\ge H_k+H_l,\qquad \sqrt{4-r_{kl}^2}\ge B_k+B_l. $$
Give each inequality a nonnegative multiplier. The terms split into two face contributions and a one-variable pair contribution. In a four-connected triangulation $kl$ must be a nonedge, since a four-clique would force a separating triangle. The exploratory [implementation](graphs/hinge.py) also uses the stronger length bounds. It gave sampled margins about $-.0695$ on 430 and $-.0675$ on 8400. The combined changes help but leave a large gap. The multipliers are not part of the existing verifier.

For the difficult cells add the typed circular kernels of the older proofs **selectively**. With root $i$, let $u=t_{ij},v=t_{ik},w=t_{jk}$ and use the real and imaginary parts of the projected complex directions. Their degree-$m$ kernel is
$$C_0=1,\quad C_1=w-uv,\quad C_{m+1}=2(w-uv)C_m-(1-u^2)(1-v^2)C_{m-1}.$$
Use sums of squares $\sum_i\|\sum_{j\ne i}F_{ij,m}(u)\xi_{ij}^m\|^2$ on the chosen stars, with the appropriate diagonal contributions. Add ordered multipliers $\lambda_{ij}(u)$ on the exact identities
$$ \frac{1+u}{2r_{ij}}+\sum_{k\ne i,j}\frac{w-uv}{r_{ik}^3}=0. $$
The first term must be retained. Split each pair budget among the incident tests with exact total and clear positive chord denominators. An optional extra constraint at a root is nonnegative second variation. For tangent vectors $v_i$ the expression is
$$ \sum_{i<j}\left[\frac{3((x_i-x_j)\cdot(v_i-v_j))^2}{r_{ij}^5}
 -\frac{|v_i-v_j|^2}{r_{ij}^3}+\frac{|v_i|^2+|v_j|^2}{2r_{ij}}\right]\ge0.$$
Use it only where there is an identified unstable direction, with vectors projected into the actual tangent planes. The endpoint identity already handles the smallest neighbourhoods. These proposed extensions still require working dual data and exact replay.

### 3. Use a complete edge-variable fallback

A triangulation has 69 edge lengths. Given lengths of a triangle and an oriented shared edge, there is a unique position for its third vertex on the prescribed side. Take a root face, fix its first point, its positive tangent direction to the second point and the sign of the third point. Continue along a spanning tree of the dual graph. In the frame
$[x_i,(x_j-u x_i)/\sqrt{1-u^2},(x_i\times x_j)/\sqrt{1-u^2}]$
the next point has coordinates
$$ (v,(w-uv)/\sqrt{1-u^2},\ \pm\sqrt{1+2uvw-u^2-v^2-w^2}/\sqrt{1-u^2}). $$
Orientation fixes the sign. Use a short path or several paths and intersect the enclosures. There is no independent sign choice on each new triangle. For a convex hull containing the origin the face orientations are coherent even along a flat diagonal.

Introduce only the two lengths needed when encountering a new vertex. There are $3+2(25-3)=47$ independent chart variables before inequalities. The 22 other edge lengths are recovered and checked for compatibility. Use extra edges as redundant interval variables when useful. Face determinant bounds keep the denominators away from zero. Test the 47 independent equilibrium equations in the chart, or all tangent equations, with interval Newton cuts and a **verified** bound on the derivative remainder. Intersect with angular closure, support inequalities, nonedge gaps and the cumulative long-edge counts. Every split covers both closed halves. Do not equate failure of Newton contraction to absence of a solution.

This gives a completeness argument for the fallback, not a practical size estimate. Suppose the only global orbit is the certified one. On the compact separated feasible sets, any nested fair subdivision outside the open candidate stopping region has a limit. If compatible, it must have energy strictly above $E(X_*)$ or be covered by an available stationary exclusion. One can tighten the incumbent toward $E(X_*)$ by evaluating rational feasible tuples converging to the local critical point. **A fixed decimal cutoff need not suffice for this argument.** A convergent interval evaluation will ultimately close such a branch. An incompatible limit fails a closed constraint. The finite-branching tree lemma then gives finite termination, conditional on uniqueness. This argument alone gives no reasonable complexity bound in 47 dimensions.

## Original pilot estimates and alternative graph generation methods

A raw all-graph strategy is expensive. In [four plantri shards](census/README.md), 124,326 of 61,251,524 outputs passed the degree and separator rules. Extrapolating the fraction merely to estimate scale gives roughly $2.9\cdot10^8$ graphs. At 15 kB per graph this would take more than 4 TB before any subdivisions. The four residues are not a uniform census. The 116 fullerenes are just the $n_4=n_7=n_8=0$ stratum.

I recommend these steps in order.

1. **Enumerate disks with completed stars.** Choose a degree-four root if available, otherwise a degree-five root by Euler. Break ties with the least cyclic neighbour-degree word up to reversal. The two-ring identity fixes its first two layers up to extra chords among the outer vertices. Complete open rows in a deterministic order, recording all previously exposed labels met along the boundary and any new labels. Equivalently, on a directed boundary edge expose the third vertex of its incident missing face. It is either an unused label or an occurrence on that boundary, in which case the induced chords may split the disk. Preserve all resulting disks, including empty triangles. Reject a separating triangle, a four-cycle with two vertices already forced on each side, or a five-cycle with five forced on each side. Check remaining degree capacity and open-face counts, including the global bound on fours. The complete search must prove its coverage by induction on remaining faces. Store full boundary and graph state when merging, and verify every symmetry used.
2. **Reject partial patterns early.** The current patch tests demonstrate the arithmetic. They do not yet provide a large enough library. Minimize each successful pattern by deleting stars and reoptimizing, then reuse it under injections. Run the enumeration first on a fixed shard and report counts by prefix size and verified bytes per discarded completion. In the [pilot](patches/prefix.csv) most short prefixes survived. The practical bottleneck is getting pruning further up the tree.
3. **Replace per-graph continuous minimizations with shared bounds.** For a face of height $h$ and ordinary chord angles $A+B+C=\pi$, each side has $r=2\sqrt{1-h^2}\sin A$ and $s=\arctan(\cot A/h)$. The implemented face price is a sum of three functions $g_i(h,A_i)$. For any slope $m$ and height band $J$, a rigorous upper bound is
   $$m\pi+\sum_i \sup_{h\in J,A\in I_i}\left[g_i(h,A)-mA\right].$$
   Narrow the $I_i$ using the chord constraints and angle sum. This replaces a three-dimensional face table by a shared table in two variables. Store interval upper and lower bounds for the basis functions, allowing signed linear combinations with directed rounding. Use adaptive subdivision only where a common bound is insufficient. Verify rounded Gram factors, regardless of how they are found. For large margins regenerate witnesses in a deterministic short search and check them immediately. Keep exceptional witnesses only. The optional generator must fail visibly on missed cases.
4. **Escalate only the residue.** In the [mixed-degree pilot](census/sample.csv) all 48 sampled validation margins were positive. The weakest and strongest were interval-certified. On the [116 degree-5/6 graphs](graphs/margins.csv) only 53 validation margins were positive and six have interval proofs here. These are different populations. In particular the mixed sample does not predict the number of hard cases in the full enumeration. Before mass production the hard-graph test should close one complete noncandidate near the minimum and the four 430 branches, with logs of every unresolved leaf.

## End condition

A finished proof consists of the mathematical reductions, a checked exhaustive generation or covering of the residual graphs, and a covering tree for each that ends only in verified exclusions or in a certified neighbourhood. Then every global minimizer agrees with $X_*$ modulo $O(3)$ and permutations. The local energy enclosure, symmetry and face data would become global conclusions immediately. No assumption of the symmetry of a minimizer, generic position, or a lower bound on the energy gap to the second-best orbit is permitted. The [exhaustive graph reduction](engine/README.md) and local endpoints are now available. **The continuous coverage of the remaining graphs is open.**
