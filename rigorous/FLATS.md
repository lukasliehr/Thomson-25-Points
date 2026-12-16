# Hulls and simultaneous prices of eight diagonals

## Forgetting the flat diagonals

The [earlier face theorem](../flips/README.md) guarantees at most four quadrilateral facets. Their chosen diagonals have disjoint incident triangle pairs. Run `python -B rigorous/hulls.py` after checking [the new words](left.txt). The script applies the previous closure test to those words. Every omitted diagonal in a possible state must flip to another possible state, with the remaining marked edges transported by the same permutation. Every actual hull survives the iterative deletions because each of its triangulations is necessary. A state may survive without having any geometric realization.

The script deletes the marked diagonals, retaining cyclic orders. It tries all directed roots of degree five and both orientations, and checks an explicit isomorphism to the resulting least word. There is always a degree-five root. The input has at least ten fives and deleting four edges can affect only eight vertices. Two identical canonical words describe the same possible unsplit map. The [ledger](hulls.csv) gives a representative triangulation and the zero-based edges to delete, along with the canonical unsplit word. The first column counts quadrilaterals. Simplicial hulls are already listed in [left.txt](left.txt).

The replay also checks the following restrictions on the actual hull.

* If a seven remains, distinct quadrilateral facets are vertex-disjoint.
* If two fours remain, two of the quadrilateral facets share an edge.
* With four quadrilateral facets, no vertex belongs to more than two of them.

## Using the same eight lengths twice

Run `python -B rigorous/diagonals.py --jobs 4`. The checker uses the **same coefficients** as the earlier [complementary-triangulation comparison](../facets/README.md). In decreasing order the eight diagonal lengths of four quadrilaterals now satisfy

$$
(d_1,\ldots,d_8)<(1.110,1.110,1.075,1.075,1.065,1.060,1.055,1.055)
$$
componentwise. They also satisfy
$$
\sum_{j=1}^8 d_j<8.461,\qquad \sum_{j=1}^8(d_j-1)^2<.062.
$$
All these statements are conditional on four quadrilaterals occurring.

For each required state, use the triangulation with its four marked diagonals and the complementary triangulation with all four other diagonals. The previous flip argument works unchanged. Violating any of these permutation-invariant conclusions would be a property of the point set in **every** triangulation. The checker verifies that deleting the states covered by the following bounds and propagating deletions leaves no possible violation.

In both triangulations partition each of the same eight labeled chord lengths into 50 closed intervals of width .005 from .925 through 1.175. The domains follow from the exposure and cofacial bounds. [The interval code](diagonals.cpp) gives, on the common grid, two inequalities
$$
2^{42} E\ge A-\sum_e P_e(j_e),\qquad
2^{42} E\ge B-\sum_e Q_e(j_e).
$$
Here $j_e$ is the bin of diagonal $e$. In one triangulation $P_e$ prices two faces sharing the chosen diagonal, with their common bin. In the other $Q_e$ prices that same chord as a nonedge, or vice versa. A face has at most one marked edge. The eight coordinates are keyed by the original unordered vertex pairs.

For integers $0\le t\le16$, set $W_e=tP_e+(16-t)Q_e$ and $C=tA+(16-t)B$. Then $16\cdot2^{42}E\ge C-\sum_e W_e(j_e)$. For any subset of $m$ coordinates required to be above a given grid threshold, maximize each $W_e$ separately under just that restriction. If some $t$ gives a lower bound above 243.8127603, the subset cannot occur. Testing all subsets of size $m$ yields an upper bound on the $m$th largest length. Binary search is valid because the restricted maxima are monotone in the number of admitted bins. Equal bin endpoints are included in both adjacent bins. The reverse search tests short lengths in the same way.

For the sums use $t=8$. Put $D=16\cdot2438127603\cdot2^{42}-10^7 C$. For any bin majorant $h$ of a statistic and any positive integer $w$,
$$
w\sum_e h(j_e)< D+\sum_e\max_j(10^7 W_e(j)+w h(j))
$$
for a minimizer, by the strict feasible upper bound. Use the right endpoint in thousandths for length and the larger squared endpoint deviation from 1000 for squared error in millionths. The respective weights are $151\cdot2^{49}$ and $115\cdot2^{42}$. All comparisons after the interval price computation use Python integers.
