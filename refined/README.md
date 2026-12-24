# From 25 to 19 possible triangulations

Every triangulation of the convex hull of a minimizing 25-point Thomson configuration is isomorphic, allowing a common reversal of cyclic orders, to one of the [19 labelled words](left.txt). There are 12 with degrees five and six only, five with one seven and two with one four. This is a necessary list. It does not assert that every word admits a minimizing realization. [Three of these words](../closing/README.md) have since been excluded.

The [common frame](FRAME.md) uses 62 fixed edges and just seven binary diagonal choices. Each triangulation is at most three such choices from the template. There is also a separate comparison to four possible reference words. Every one of the other 15 words reaches **59, 60, 73 or 1912 by one flip**. The frame checker finds such a flip for each word, including its link-order isomorphism. It uses no geometric claim about a continuous path between triangulations.

[Four-point reconstruction](../anchors/README.md) in this labelling uses [the same fourteen matchings](choices.txt) on all nineteen maps. The 19 integer witnesses in [match.xz](match.xz) take 137,612 bytes. This is a separate comparison on the final words. It gives the same .85 score threshold as the compact version.

[The shared-chart comparison](LOCAL.md) checks recovery and stopping in the 14 charts at each of the four references, including the orientation change for one of the larger regions.

The [eight-choice variant](../net/README.md) uses a score threshold of .976 and an oriented reconstruction from 39 actual edge lengths. It is an alternative to the fourteen choices at .85. The [global distance comparisons](../lens/README.md) apply to all 19 maps and permit export of the remaining 4,537 regions. The driver below includes both additions. They use the [enlarged local proof](../arcglobal/README.md).

## Complete map exclusions

Starting from the [25-map theorem](../remaining/README.md) and the [analytic stages](../compact/analytic.sh), run

~~~sh
bash refined/replay.sh 12
~~~

[check.py](check.py) compares the input words to the earlier checkpoint, checks that the file domains are disjoint, replays the integer bounds and verifies the exact complement. The six [ledger rows](excluded.csv) use the same [spline price](../consistency/README.md) and [binary covers](../enclosure/README.md) as the previous stage.

| Excluded ID | Branch | Leaves |
|---:|---|---:|
| 55 | high | 987 |
| 388 | high | 966 |
| 2449 | high | 491 |
| 2463 | high | 423 |
| 13002488 | mixed | 1,858 |
| 13201265 | mixed | 1,723 |
| **Total** | | **6,448** |

The six compressed trees use 26,835,796 bytes. All leaf numerators over $2^{42}$ exceed $243.8127603$ after division. The lowest is $1072299992537622$, still above $243.81279048$ after division. There is no assumption that a fitted matrix is optimal or that a quadrilateral is present. Every split covers the two closed subintervals. The recursion guard is 80 to allow the depth-41 cover of word 55. The prior 40-level programming limit played no role in the bound. The option `--tally` omits the numerical comparisons.

## Conditional exclusions on the true hull

Generate all possible sets of inserted diagonals independently from the new list as in [the unsplit hull argument](../rigorous/FLATS.md). Before additional prices there are 49, 48, 16 and 1 possible hulls with respectively one through four quadrilateral facets. [The flat ledger](flat.txt) uses the [same format and proof](QUADS.md) as the compact comparison, applied to this smaller list. Each exclusion must identify a representative with the exact marked pairs in the recomputed hull table. Only that unsplit word is removed. In particular these results never discard a simplicial realization of the same triangulation.

The nine conditional covers use 3,143 leaves and 13,920,892 compressed bytes. The weakest of these lower bounds exceeds 243.81286484. The [remaining unsplit words](hulls.csv) and the [simplicial words](left.txt) give **at most 124 possible hulls** in total.

| Number of quadrilateral facets | 0 | 1 | 2 | 3 | More |
|---|---:|---:|---:|---:|---:|
| Possible hulls | 19 | 49 | 45 | 11 | 0 |

* The hull has **at most one vertex of degree outside five and six**. That vertex, if present, has degree four or seven.
* Three quadrilaterals must be **pairwise vertex-disjoint**, and every vertex then has degree five or six.
* No two quadrilateral facets share an edge. With exactly two quadrilaterals they may still share a vertex in the list.

[hulls.py](hulls.py) checks these restrictions and compares the entire canonical list. All bounds apply also to degenerate Delaunay ties. The compact comparison on the earlier list can instead be replayed independently with the flag `--compact`. No equality to the candidate energy is concluded by these graph restrictions.
