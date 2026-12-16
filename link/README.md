# The short graph is two-connected

For a putative global minimizer write $G$ for **any** triangulation of its convex hull. Write $H$ for the graph on the same vertices joining pairs at chord distance **strictly below** .925. Every such pair is a true hull edge by [the marked-point bound](../marked/README.md). Call all other edges of $G$ long. In particular a diagonal of a flat facet is long.

The following results do not need the large graph enumeration.

1. $H$ has minimum degree at least two. At most one vertex has degree two.
2. If $n_i$ counts triangles of $G$ with exactly $i$ long sides, then $n_2+3n_3\le4$. More generally this inequality holds for the counts obtained by marking **any subset** of the long edges and counting marked sides.
3. $H$ remains connected after removal of any single vertex. Its faces are bounded by simple cycles of at most eight edges. In fact
   $$\sum_{f\text{ face of }H} (|\partial f|-4)_+\le4.$$

There are at least 56 edges in $H$ by the separate [density calculation](../marked/DENSITY.md). Thus this gives a small class of plane maps in the style of the contact graphs used at 15 and 16. In particular deleting the long edges never requires a disconnected map or a face boundary that visits a vertex twice.

Run `python -B link/check.py` from the project directory. It reads six small integer arrays. See [the replay](../run/link.log). The other prerequisites are [support](../fan/README.md), [cofacial length](../marked/EDGE_BOUND.md), [four-connectivity](../valence/README.md) and [short separators](../separators/README.md).

## Local inequalities

Take three chord lengths $a_i$ opposite the corners of a face. As in the [triangle formula](../bulk/README.md), let $C_i$ be the cosine of the opposite plane angle, $s_i=\arcsin(2C_i/\sqrt{4-a_i^2})$ and $\alpha_i=s_j+s_k$ the corresponding spherical angle. Put $B=\sum s_i-\pi/2$. This is half the spherical area, so $\sum_f B_f=2\pi$. The angles at a vertex sum to $2\pi$. The two plane-angle cosines across an edge have nonnegative sum.

Scale all entries in each JSON array by $10^{-11}$. Entries 0 through 12 are the nonnegative coefficients $h_l$, $1\le l\le13$, of $P(r)=\sum h_l P_l(1-r^2/2)$. Next come $c,F,p,\lambda$, then two lists of ten nonnegative spline values, then $\nu$, and in the two-vertex tests one further constant $J$. Indexing starts at zero. Each spline $w_0,w_1$ vanishes below .70 and interpolates its value zero there and its ten values at .75, .80, through 1.20. No argument above 1.175 is required.

The verifier checks $1/r-P(r)>c$ for $.925\le r\le2$. Put $g=(1/r-P)/2$. For each of the specified patterns it also checks
$$
\sum_{i=1}^3(g(a_i)-w_{e_i}(a_i) C_i) >
 F+\lambda B+\nu\sum_{i\in M}\alpha_i+Z.
\tag{1}
$$
Here $e_i$ is the mark on the opposite edge, $M$ is the set of selected vertices in the face, and $Z$ is given below. The $e_i$ are consistent on the two occurrences of every edge. Thus, by harmonic positivity, summing (1) gives
$$
 E> L+2\pi\nu s+\sum_f Z_f,
 \qquad L=231c-\tfrac{25}2\sum_l h_l+46F+2\pi\lambda,
$$
where $s$ is the total number of selected vertices. The same Delaunay sign suffices along a flat diagonal.

* In [star.json](star.json), select one vertex. Mark exactly its spokes, so there are zero or two marks per triangle. Use $Z=p k/2$, where $k$ counts **short marked** sides. If the vertex has at most one short neighbor, $\sum_f Z_f\ge p$ because $p\le0$. The verified lower bound $L+2\pi\nu+p$ exceeds 243.8127603 by more than .046.
* For two selected vertices, mark edges with exactly one selected endpoint. Again there are zero or two marks. Use $Z=p k/2+J[|M|=2]$. Suppose both vertices have at most two short neighbors. In [short.json](short.json) their mutual edge is short. At most two short marked edges remain. In [long.json](long.json) their mutual edge is present and long, and at most four short marked edges are possible. There are exactly two triangles containing both vertices in either case. In [none.json](none.json) the mutual edge is absent, so no triangle contains both and at most four short marked edges are possible. The three lower bounds $L+4\pi\nu+2p+2J$, $L+4\pi\nu+4p+2J$ and $L+4\pi\nu+4p$ all exceed 243.8127603. In a doubly selected triangle the unmarked side joins the two selected vertices. Their angle sum is $2s_0+s_1+s_2$ with side zero unmarked.
* In [cut.json](cut.json) take no selected vertices. Mark an arbitrary subset of the long edges. Count triangles by number of marks. Use $Z=0,0,p,2.7p$ for zero, one, two or three marks, respectively. If $n_2+3n_3\ge5$, then $n_2+2.7n_3\ge4.7$ by integrality, considering $n_3=0,1,\ge2$. Here $p>0$ and $L+4.7p>243.8156$, a contradiction.

[check.py](check.py) uses the centered first derivative enclosures of the [bulk verification](../bulk/README.md) on the same three-variable domain. It partitions at every spline knot and at .925, and orders variables only when simultaneous exchange preserves the entire pattern. At exactly .925, use the closed interval starting at .925. In the first four tests only the contribution of the short side of this partition is charged at the negative rate. For the last test each marked edge is restricted to the long interval. Upper limits of recursion cause failure. Only the rational and Arb inequalities decide success. Optional numerical regeneration uses `python -B link/discover.py new-directory` with the search dependencies. The final result is independent of the optimizer.

## From the counts to connectivity

For a connected graph embedded on the sphere and a partition into two nonempty connected vertex sets $A,B$, the crossing edges form a minimal edge cut. Their duals form a simple closed circuit. To see this, each facial walk changes sides an even number of times, so the dual subgraph has even degrees and contains a circuit. A simple dual circuit gives a cut by the Jordan curve theorem. Minimality uses all the crossing edges. Consecutive crossing edges at a triangular face share one endpoint.

If $H$ were disconnected, contract its components in $G$ and cut a spanning tree of the contracted graph at an edge. On undoing contraction we obtain $A,B$ connected in $G$, without short crossing edges. Each side contains at least three vertices by the minimum degree in $H$. There are at least three different crossing endpoints on each side, since deleting at most two would otherwise disconnect $G$. On the dual circuit a step changes one endpoint. A cyclic sequence visiting at least three different values must change at least that many times. Thus at least six steps are needed. Each step is a triangle with two long crossing edges. This contradicts the marked-side count.

Suppose now that $H-v$ is disconnected. In the connected graph $G-v$ make the same partition using the components of $H-v$. Every component of $H-v$ has at least three vertices. A singleton would have had degree at most one, and a two-vertex component would give two vertices of degree at most two. Both $A$ and $B$ have neighbors of $v$ by connectivity of $H$. The embedding of $G-v$ has one exceptional face, the link of $v$. The dual circuit visits it exactly once since this link contains vertices of both colors. Removing that step leaves a linear sequence of $t$ crossing edges with $t-1$ intervening triangular faces.

All $t$ crossing edges are long. Mark just these in the original $G$. Then $t-1\le4$. Consecutive edges in the linear sequence share an endpoint, so the total number of distinct crossing endpoints is at most $t+1\le6$. Each side has at least three by four-connectivity of $G$, since one can delete $v$ and the endpoints on that side. Thus each has exactly three. Take $B$ to be the larger side, of size at least 12. Deleting $v$ and its three fellow cut vertices on side $B$ separates $A$ from at least nine remaining vertices of $B$.

This is impossible. A separating set of four in a four-connected triangulation contains a separating four-cycle by the [boundary argument](../engine/README.md#scope). It uses the whole set, is chordless, and each open side is connected on its interior vertices. Indeed in a triangulated disk without boundary chords the faces communicate across edges with an interior endpoint. The [four-cycle theorem](../separators/README.md) says one side is a single vertex. The two separated groups above each have size at least three.

## Faces after deleting long edges

Since $H$ is a two-connected plane graph, each face boundary is a simple cycle. Restoring the omitted edges triangulates each such disk with no interior vertices. If the boundary length is $b\ge4$, the triangle adjacency tree has $b-2$ nodes with degrees one, two and three. These degrees count long sides. For this tree $b-4=N_2+2N_3$, by the degree sum. Summing over disks gives
$$\sum_f (|\partial f|-4)_+=n_2+2n_3\le4.$$
In particular at most four faces exceed quadrilaterals, and at most one triangle in the entire triangulation can have three long sides.

## Joint budget for the binary edge choices

There is a stronger joint bound on the number $m$ of long edges and the number $j=n_2+3n_3$ of pairs of long sides counted within triangles. It also works for an arbitrary marked subset of the long edges.

$$ m+j\le 13,\qquad j\le4. $$

The second inequality was proved above. For the first, the sixth table [joint.json](joint.json) has the same layout as the cut table. No vertex is selected. Use $\nu=0$ and ignore the last optimizer entry, deriving the single-mark price exactly as $p/4$. The four extra prices $Z$ in (1), in order of increasing number of marks, are $0,p/4,p,2.7p$. Hence
$$
\sum Z_f = p(n_1/4+n_2+2.7 n_3)
\ge p(m+j)/2
$$
by $2m=n_1+2n_2+3n_3$. The interval calculation verifies $L+7p>243.8142$, with $p>0$. This proves the claimed integer bound. For instance if 13 edges are long, no two of them belong to one triangle. All 13 missing edges of the short graph then come from separate quadrilaterals. See the [elimination algorithm](../patterns/README.md) for a way to impose both budgets without explicit enumeration of edge subsets.
