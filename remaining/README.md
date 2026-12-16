# The 25 remaining triangulations

For 25 distinct unit vectors consider the unordered sum of reciprocal chords. **Every triangulation of the hull of any global minimizer is one of [25 explicit cyclic words](left.txt)** up to relabeling and reversal of orientation. This is a necessary list. It does not assert existence of a stationary realization of every word.

After [the 37-map checkpoint](../rigorous/README.md), the [new exclusion ledger](excluded.csv) removes 12 more maps. The 5,092 terminal boxes use the same [harmonic and angular inequality](../consistency/README.md). Every integer numerator is checked against the exact threshold 243.8127603 with scale $2^{42}$. The smallest is $1072300026967284$, from mixed ID 12800058. The feasible candidate has energy strictly below 243.812760299. These comparisons are disjoint from the separate lower-bound calculation in the full archive.

## Geometry

The [finite check](shape.py) and [paths](paths.txt) yield the following conclusions for any triangulation.

* Of the 25 words, 14 have only degrees five and six, seven have a single seven, and four have a single four. **A four and a seven cannot coexist.** Every neighbor of a four has degree six, by the [earlier restriction](../enclosure/structure.py).
* After relabeling, all except high ID 57 are within two flips of catalog 8400, high ID 1911. Thus 24 of the 25 words share at least 67 edges with this one template. The stored paths have lengths zero, one and two for 1, 6 and 17 words respectively. High ID 57 has a three-flip path to 8400 and a two-flip path to 430 in the [earlier ledger](../rigorous/paths.txt). The paths are explicit upper bounds on distance.
* The original [flat-diagonal propagation](../flips/README.md) on the smaller input set now suffices to exclude five quadrilaterals without auxiliary flat-diagonal price certificates. It also excludes any two marked diagonals incident to a common triangle. Hence each facet has at most four vertices.

The [unsplit hull ledger](hulls.csv) gives upper counts by number of quadrilateral facets. With no quadrilaterals there are at most 25 cases. With one through four quadrilaterals the respective counts are 68, 70, 26 and 3. Deleting a flat diagonal can decrease degrees, so we verify the hull statements separately using the [canonicalization argument](../rigorous/FLATS.md).

* No unsplit hull has both a four and a seven.
* The **only** remaining combinatorial possibility with two fours has two adjacent quadrilaterals. Its representative comes from high ID 2450 by deleting the edges $(17,24)$ and $(18,19)$ with zero-based indices.
* If there are four quadrilaterals, no two share an edge. There is at most one four and no seven.

## Replay

After the verified input set of 37, run

~~~sh
python -B remaining/check.py --jobs 12
python -B remaining/shape.py
~~~

Both the [compact chain](../compact/CORE.md) and the full driver use this stage. The `--tally` flag on the first command omits numerical tests and carries no energy conclusion.

## Why the coefficient data can be small

The positive harmonic terms depend on each $25\times16$ matrix $Y_\ell$ only through $Y_\ell Y_\ell^T$. A change of column basis by any orthogonal matrix is free. For $Y=U\Sigma V^T$, use $U\Sigma$, choosing the sign of each column to make its largest-magnitude entry positive. This tends to move very small singular directions into columns that round entirely to zero. Leading columns, other columns and angular coefficients can use different dyadic precisions. The stored scale is still $2^{26}$. Once quantized, every matrix is treated as new input. The [original integer checker](../enclosure/parallel.cpp) recomputes its bound from scratch. The proof never assumes that truncation or a computed singular-vector basis preserves a margin.

The matching to 8400 can now be used on all but one word. A full global proof still needs the continuous comparison, including the candidate and the nearby saddle sharing the 430 triangulation. See [the reduction to 42 real parameters](../center/OMIT.md).
