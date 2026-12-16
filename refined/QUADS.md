# At most three quadrilateral facets

This test starts at the [25-map checkpoint](../remaining/README.md) and stands independently of any later exclusions. Run

~~~sh
python -B refined/hulls.py --compact --jobs 12
~~~

Of the 25 triangulations, every possible selection of edges inserted into flat faces must pass the [diagonal-change test](../flips/README.md). Every triangulation obtained by switching the diagonal of a quadrilateral must again be on the list. The [unsplit hull enumeration](../rigorous/FLATS.md) uses cyclic links and explicit isomorphisms including reflection. The independent enumeration checks that no set of five inserted diagonals survives, and no surviving set has two inserted diagonals in the same triangular face. This rules out facets with at least five corners. Deleting the diagonals gives exactly three possible unsplit words with four quadrilateral faces.

Here are their representative triangulations and the complete covers of their conditional length domains. Labels start at zero.

| Word | Inserted diagonals | Leaves |
|---|---|---:|
| 55 | 0–6, 11–18, 12–21, 22–23 | 497 |
| 59 | 0–3, 2–9, 6–7, 21–24 | 35 |
| 59 | 2–9, 6–7, 9–18, 11–21 | 40 |

Every realization of a listed unsplit hull admits the indicated triangulation by inserting those diagonals under a cyclic isomorphism. Consequently it suffices to exclude this **one** marked triangulation for that unsplit word.

## Conditional pricing

In each marked quadrilateral both diagonals are cofacial and neither is an exposed edge. Therefore both have length in $[.925,1.175]$ by [exposure](../marked/README.md) and [support](../globalplus/SUPPORT.md). Retain the graph-distance bounds on all other pairs. For each marked edge the two signed angles opposite it sum to **zero** by coplanarity. Thus in [the spline inequality](../consistency/README.md) the pressure coefficients for a marked diagonal may have either sign. Every other pressure remains nonnegative.

The [diagonal extraction](../flips/settings.h) joins the incident triangles and collects both diagonals of each quadrilateral. [prove.cpp](prove.cpp) initializes these length ranges and the pressure flags. It uses the [same tree reader and worker loop](../enclosure/parallel.cpp) as the complete map exclusions, with a different input header. Each branch splits a closed range at an internal integer number of thousandths. Both closed children are required. The leaf arithmetic from [proof.h](../consistency/proof.h) gives an integer numerator with denominator $2^{42}$. Every numerator must exceed $2^{42}(243.8127603)$. Parallelism affects the order of work only.

Each compressed input is one losslessly encoded tree in the [matrix format](../enclosure/codec.py). In [four.txt](four.txt) the columns are the file number, word ID, least verified numerator, number of leaves, number of marked edges and their endpoint pairs. The file number selects the corresponding file with prefix **flat** and extension **.xz**. The first header line of each decoded file is 1. Its second line gives the ID, number of marked edges and their endpoint pairs. The tree immediately follows. The checker compares the verified record to the ledger, and each set of marked edges to the exact representative in the recomputed unsplit hull list.

The three strict comparisons rule out every hull with four quadrilaterals. They do not exclude the underlying triangulations without those simultaneous flatness conditions. In the full project the later graph and conditional exclusions have their own ledger.
