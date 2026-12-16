# What changing the diagonals proves

Use the [final list](../enclosure/left.txt) of admissible triangulations of a global minimizer. Two statements use diagonal changes in different ways.

* **Proximity of the maps.** After a relabeling, each remaining map has at least 66 of its 69 edges in common with the candidate map 430. The same holds for map 429. If one can choose from three particular reference maps, at least 67 edges agree. These are assertions about abstract embedded graphs. They impose no bound on differences in the actual edge lengths.
* **Shapes of the true hull faces.** Every facet of a minimizing hull has three or four corners. There are at most four quadrilateral facets. This uses the fact that every triangulation of the same flat face must survive the global exclusions.

To check the assertions run `python -B flips/check.py` from the project directory after [the preceding verification](../advance.sh) up to this step. [The log](../evidence/finalquads.log) gives the checked counts. The code uses the [short-graph degree theorem](../short/README.md), [joint budget](../link/README.md) and the [diagonal price checker](../consistency/README.md).

## Map identification

The code uses the cyclic adjacency lists. The elementary operation on an edge $uv$ in triangles $uva,uvb$ deletes $uv$ and joins $a,b$. The affected link orders change by deleting the opposite endpoint at $u,v$ and inserting the new opposite vertex between $u,v$ at each of $a,b$. The two new endpoints are nonadjacent in the starting map by four-connectivity and the absence of a four-clique. Every admitted map has vertices of degree five. The [canonical code](../fast/match.py) tries all degree-five roots, first darts and senses, numbering newly encountered vertices in breadth-first order. Any isomorphism up to reflection permutes these choices. Equal codes give an explicit matching. The checker verifies the permutation in every link. A degree multiset of the neighbors at each vertex provides an inexpensive invariant for rejecting impossible matches before computing a canonical code.

[hub.txt](hub.txt) is a larger auxiliary collection of 141 maps. It contains all 69 relevant maps. Irrelevant intermediate maps can only supply extra legal **combinatorial** paths. Nothing about geometric realizability through these paths is assumed. The checker composes the permutations and verifies the edge intersection directly. A path of length $k$ changes at most $k$ of the original 69 edges.

| Target maps by residual ID | Distance 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| [60 alone](candidate.txt) | 1 | 20 | 36 | 12 |
| [59 alone](saddle.txt) | 1 | 9 | 32 | 27 |
| [60, 59, 1320](centers.txt) | 3 | 25 | 36 | 5 |
| [60, 986, 29400066](nearby.txt) | 3 | 31 | 35 | 0 |

These are lengths of the selected paths in this collection. The last row need not correspond to three known critical points. The catalog indices for high IDs 60, 59 and 1320 are 430, 429 and 6066. Each path row contains the source ID, target ID, a 25-letter permutation sending source labels to target labels, and the successive deleted edges with the new intermediate graph IDs. `--write` regenerates these tables. Entries in the last column of a path row use the current map's labels. The code proves the assertions by recomputation.

## A finite test for simultaneous flat diagonals

Let $S$ be **any subset** of the added diagonals when triangulating the facets of a putative minimizing hull with underlying triangulation $G$. No true hull edge is included in $S$. For every $e\in S$, reversing that diagonal gives another triangulation of the same minimizing configuration. Each of the other designated diagonals persists. This observation allows a deletion algorithm on states $(G,S)$.

1. Begin with the empty subset at every admissible map. Extend to size $n$ by appending an edge larger than the previous ones. Require every $(n-1)$-subset to have survived. Every designated edge must have a flip to a map in the 69-case list. Endpoints of the old edge must have degree at least five and the two new endpoints degree at most six before that flip.
2. All designated diagonals have lengths above .925 since a shorter pair would be an exposed edge. Therefore $G-S$ contains the short graph. It has minimum degree at least three, and at most three vertices of degree three. If $j$ counts pairs of edges of $S$ sharing a face, $j\le4$ and $n+j\le13$. Drop a state violating these tests or covered by one of the checked prohibitions below.
3. For each remaining state and each $e\in S$, change that diagonal, replace it in $S$ by the new diagonal and transport the set by a checked isomorphism to a listed graph. If this image is absent, discard the state. Repeat until no state changes. One verified isomorphism per flip suffices since the entire hypothetical configuration can be relabeled by that permutation.

No true state can be lost. This follows by induction on subset size followed by induction on deletion rounds within each size. In this calculation only images **inside the final list** are permitted. An arbitrary intermediate graph used in a proximity path is never substituted for an admissible image here.

For the full set of added diagonals the components under sharing a triangle are exactly the separate triangulated polygonal facets. The dual of a triangulated disk polygon without interior vertices is a tree. A component with $k$ diagonals comes from a polygon with $k+3$ vertices. Thus it suffices to classify the surviving subsets. The numbers at sizes one through four are 591, 1,787, 2,285 and 1,124. There is no surviving pair sharing a triangle, and no subset of size five survives. Larger subsets are therefore impossible. These counts are upper bounds on states, without a claim that any state is realized.

## Eleven continuous prohibitions

The [small additional bundle](quads.xz) consists of 11 states with five designated diagonals, covered by 14 leaves. The [integer verifier](prove.cpp) checks them against an [intermediate superset](intermediate.txt) containing the final list. Each record specifies the graph ID, number of diagonals, ordered endpoint pairs and the complete split tree. It passes only if the energy floor on each leaf exceeds 243.8127603.

The triangles glued along a designated diagonal lie in one supporting plane. Planes therefore agree throughout each glued component, because a triangle determines its plane uniquely. All nonedges among its vertices are cofacial chords. [settings.h](settings.h) locates them and the designated diagonals and restricts those lengths to $[.925,1.175]$. Replacing a stronger lower endpoint for a nonedge by .925 is safe. For a designated diagonal the two opposite Euclidean angles are supplementary in a cyclic quadrilateral. Their cosines are negatives, so the two signed $s$ values in the price proof sum to zero. This permits signed pressure coefficients on precisely these edges. All other pressures still have nonnegative coefficients. Outside this change the checker uses exactly the common interval bound.

The 11 states were found by grouping states into mutually reachable classes and testing representative price bounds. The replay makes no assumption that this grouping was correct. It recomputes all consequences of the supplied prohibitions from individual flips.
