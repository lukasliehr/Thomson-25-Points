# Exhaustive reduction of the triangulations

This is a finite reduction of the global problem. It enumerates the maps that can survive the structural tests and reduces them to an explicit list of unresolved maps. Each unresolved map represents a continuous problem. See [the results](../PROGRESS.md) and [the replay commands](../README.md).

## Scope

Assume a global minimizer and triangulate every polygonal facet by any choice of noncrossing diagonals. The [support and degree bounds](../fan/README.md), [four-connectivity](../valence/README.md), [short cycles](../separators/README.md), [two-ring identity](../census/README.md) and [edge inequalities](../marked/EDGE_BOUND.md) apply to this triangulation. In particular there are 25 vertices, 69 edges and 46 faces. All degrees lie between four and eight. The degree-four vertices form an independent set of size at most seven. A separating four-cycle isolates a single vertex on one side. No five-cycle has five or more vertices strictly on both sides. For a degree-four vertex the sum of its neighbors' degrees is at least 22.

Split at the existence of a degree-four vertex.

* **High.** A map without one is five-connected. Indeed, if a four-set separates the graph, take the subcomplex of faces incident to a connected component of its complement. Its boundary edges have endpoints in the four-set, since an edge with endpoint in the component has both incident faces in the subcomplex. Modulo two the boundary is a union of simple cycles. Some cycle separates a vertex in this component from a vertex in another component, as can be seen by the parity of crossings along a generic arc joining them. A triangle cannot do this, and a separating four-cycle isolates a degree-four vertex. Generate this class with `-c5a 25`.
* **Mixed.** Use the minimum-four generation with `-c4a 25` and retain only maps with a four. The residue calls use the 512 values `0/512` through `511/512`. The split hint is 16. The additional prefix rejections start at order 20, beyond the split even if an extension adds three vertices at once.

We rely on the ordinary completeness of the [plantri 5.8 generator](https://users.cecs.anu.edu.au/~bdm/plantri/) and its splitting algorithm. The source [plantri.c](vendor/plantri.c) is unmodified. Its [notice](vendor/NOTICE.txt) and [license](vendor/LICENSE-2.0.txt) are included. The [build](build.sh) checks its SHA-256 digest. The generator is part of the trusted computation. The residual files alone cannot certify that no map was missed.

## Why the early rejections preserve coverage

The [lookahead](early.h) changes only the minimum-four generation. Refer to `scanmin4c`, `extend_four`, `extend_five`, `extend_S`, `is_min4_four` and `min4_four_legal` in plantri.c. At an intermediate order $n$ write $k=25-n$, $f$ for the current number of fours and $b=\sum_v(d_v-8)_+$.

1. A four-extension removes an edge $xz$ with incident third vertices $y,w$. The new vertex is joined to $x,y,z,w$ in cyclic order up to reversal. The degrees of $x,z$ are unchanged and $y,w$ each gain one.
2. A five-extension adds one degree-five vertex, lowers one old degree of at least six by one and raises two old degrees by one. Both deleted edges have the lowered vertex as an endpoint.
3. An S-extension adds three mutually adjacent degree-four vertices in a triangular face and adds two to each degree at that face.

In any target of the mixed class each four has two legal reductions. Both opposite pairs in its link are nonadjacent by faciality of every triangle. All neighbors have degree at least five. The canonical construction gives four-reductions priority over five- and S-reductions. Thus the last step must be a four-extension.

It follows that $b\le k-1$, since only a five-extension can reduce $b$ and then by at most one. Also $f\le7+2k-1$, since the last extension reduces $f$ by at most one and every other extension reduces it by at most two per vertex added. For a proposed four-extension the updated values are obtained directly from the degrees of $y,w$. These are the tests in the first two loops. Bounding the new $b$ by zero at order 24 is included in the same argument.

A matching of edges joining two fours has size at most $2k$. A four-extension loses at most two members through increases of endpoint degree. If $xz$ itself belonged to the matching, replace it by the edge from $x$ to the new vertex. A five-extension cannot delete an edge of the matching, and can spoil at most two by degree increases. An S-extension can spoil at most three in three steps of order. The target has no such edges. It suffices to find any matching exceeding the bound. The code uses a greedy matching for $k\le3$.

### Eliminating a penultimate five-extension

The order-24 parent of a surviving target must itself be four-connected. Any separating triangle in it must contain $xz$, since otherwise it persists. Replacing $xz$ in that triangle by the two-edge path through the new vertex gives a separating four-cycle, with both old sides still populated. Its singleton side would be a degree-four vertex adjacent to the new four, a contradiction.

Suppose order 23 has more than four fours and a five-extension follows. At least three fours survive to order 24. Choose one that is neither $y$ nor $w$ in the final extension. It is also neither $x$ nor $z$, since either would retain degree four next to the new four. Its incident edges persist. Its only possible degree-four neighbors in the parent are $y,w$. These two are nonadjacent in the four-connected parent, so if both occur they are opposite on the link. Hence there is a legal four-reduction at the chosen vertex, choosing the restored diagonal to contain any four-neighbors. This contradicts the priority required after a five-extension in `scanmin4c`. This proves the guard on `*nb`.

### Final step

At order 24 call the generator's own `find_extensions_min4_four` and filter its list. In the following inequalities all degrees are measured in the parent.

* $d_x,d_z\ge5$, $d_y,d_w\le7$ and $f+1-[d_y=4]-[d_w=4]\le7$.
* Every existing four-four edge must meet $y$ or $w$. The deleted edge cannot be a four-four edge by the first condition.
* $d_x+d_z+d_y+d_w\ge20$, since the four new neighbor degrees sum to at least 22.
* $\max(d_x,d_z)\ge 1+\max(d_y,d_w)$. Both diagonals at the new center are legal. In `min4_four_legal` a competing legal reduction with strictly larger maximum degree of the restored diagonal endpoints disqualifies the proposed reduction. No tie-breaking rule beyond this is needed.

The remaining canonical tests, nonfacial triangle tracking and output tests of plantri still run. The early arguments need no differentiability of a chosen triangulation and impose no symmetry of the point set.

## Terminal tests and accounting

The [plugin](cascade.c) applies [cuts.c](../census/cuts.c). It checks maximum degree, independence, induced four-cycles and induced five-cycles as in the [pilot explanation](../census/README.md). It can leave some impossible graphs for later tests. The five `stages` counters in the [ledger](../run/census.json) start **after** generation pruning. The two classes in this run already satisfy the four-count split when reaching the last counter, as checked by equality with `scored` in [enumerate.py](enumerate.py). The `hist` field counts surviving graphs by number of fours before the first energy test.

The [integer scanner](judge.cpp) uses the [two universal tables](../bulk/README.md). For each oriented triangular face its opposite vertices are read from the reverse directed edges. The six base-three digits in [labels.cpp](../bulk/labels.cpp) are opposite, corner, opposite, corner, opposite, corner, with the first digit least significant. The resulting three base-nine states therefore have the required order. The header generator bounds every table entry in absolute value by $2^{52}$. Even 72 such terms and the temporary differences fit in signed 64 bits. Label improvement only proposes a coloring. Every rejection obtains its score by a fresh integer sum. The two vectors in `tables` record rejections by table and starting rule, including the initial direct test. A graph contributes once.

[enumerate.py](enumerate.py) collects each successful run, confirms the accounting identity and counts the actual emitted lines. [snapshot.py](snapshot.py) requires exactly 513 names, checks all raw output files and logs, and requires identity of the high branch with the matrix input. [account.py](account.py) compares regenerated counts, histograms, rejection vectors and digests before verifying the additional assignments and interval certificates against the exact cyclic words. The printed CPU times are informational. The [progress file](../run/census-progress.txt) records completion order, cumulative part count, elapsed wall seconds, cumulative number priced, cumulative open count and summed program CPU seconds.

Mixed map identifiers are $100000r+j$ for residue $r$ and zero-based output line $j$, with the stride checked. The high branch uses a separate zero-based line index. The earlier degree-5/6 catalog has its own IDs, including 430. [Matching](../fast/mapping.csv) is by a checked permutation and one orientation sign, or by direct equality of words. An integer ID by itself never transfers a proof.

## Additional audit

The optional [comparison script](audit.sh) compares the unpriced minimum-four generator with and without the lookahead in three smaller residues using the original default split level. For each map, [canon.cpp](canon.cpp) minimizes a breadth-first code over all degree-four roots, initial darts and both senses. It omits graphs with zero or more than seven fours in both versions. Sorted files must agree with multiplicity. The three comparisons gave 29,466, 39,785 and 34,339 identical codes. This tests the implementation separately from the coverage argument.

## Reusing and extending the search

The [accounting script](account.py) loads the compressed witnesses directly. No floating optimization belongs to the proof. To experiment on a new set of residues, the following commands reproduce the sequence of proposal algorithms for one mixed group from a fresh scan. Use absolute paths for an existing census directory `raw` and a new scratch directory `out`. Run from the repository root in the search environment. Within a batch, preserve the line identifiers. A different worker count, vector library or compiler may give different proposals. Every newly accepted graph still requires a successful independent replay.

```bash
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
mkdir -p "$out/cache"
here=$PWD
(cd "$out/cache" && python -B "$here/fast/tables.py" --wide)
g++ -std=c++17 -O3 -march=native -DWIDE fast/check.cpp -o "$out/cache/check-wide"
python -B engine/sift.py "$raw" 0 128 "$out/labels.xz" "$out/rest" --find 250 --jobs 2
python -B fast/campaign.py "$out/rest" "$out/m" --numbered --jobs 2 --vector --steps 190
python -B engine/wider.py "$out/m/unresolved.txt" "$out/w" "$out/cache" 3 35 "$out/m/fits-medium"
python -B engine/wider.py "$out/w/remaining.txt" "$out/r" "$out/cache" 2 110 "$out/w"
python -B cells/refine.py "$out/r/remaining.txt" "$out/p" "$out/cache" 6 90 "$out/r"
python -B cells/supplement.py "$out/p/remaining.txt" "$out/p" "$out/extra" 4 0.0016
```

Each call presupposes a nonempty residue from the preceding one. The two tables in [bulk](../bulk/README.md) and the third one in [stronger](../stronger/README.md) must be checked before inferring any exclusion from `sift.py`. Numerical fitting can terminate without producing a proof. A failed trial in the discovery logs is never counted against the list of open graphs.
