# The degree-four word and the candidate frame

Of the [previous 13 words](../../closing/left.txt), only 13002487 has a vertex of degree four. Together with [the independent exclusion of 66](../map66/README.md), excluding this word leaves [eleven possible triangulations](../left.txt). Ten have twelve vertices of degree five and thirteen of degree six. Word 1912 has thirteen fives, eleven sixes and one seven.

## Continuous comparison

Use the [original projection inequality](../../lens/UNION.md) and the [larger local cutoffs](../cover/README.md). The [cover](local13002487.xz) consists of the reference assignments, edge cuts and integer witnesses. Each branch uses both closed children. At each leaf the checker bounds the weighted mean of projection errors by
\[
 q=(243.8127603-m/2^{42})\frac{10^5}{b}+600(5.1\cdot10^{-10}).
\]
For the same weights let \(t\) be the mean of the four cutoffs in the corresponding assignments. If \(q\le0\) the region is impossible at a minimizer. If \(0<q\le t\) some reference satisfies its local hypothesis. That forces the candidate orbit, whose two possible triangulations both have [word 60](../../alternatives/README.md). In either case 13002487 is excluded.

All 1,280 regions passed. Of these, 1,268 give an energy contradiction directly. Five more meet the previous cutoffs and seven use the new ones. The largest normalized upper bound is
\[
  \frac{1867301109137307709}{2387243898192789504}<.7822 .
\]
This occurs at `13002487_11000001101001`.

[verify.py](verify.py) recovers the binary subdivision and the true projector intervals from the stored data. It runs [the integer verifier](../../lens/price.cpp) and compares the resulting signed 64-bit numerators with [the ledger](bounds.xz) in sorted leaf-key order. Run from the repository root on the proof host.

~~~sh
python -B bridge/fours/verify.py --jobs 12
python -B bridge/hulls.py
python -B bridge/fours/frames.py
~~~

The inspection flag on the first command omits numerical verification. Search used [the existing whole-map optimizer](../../closing/search/search.py) with the wide cutoffs. The scheduling interval was 14 CPU seconds. Search choices do not enter the proof.

## Hull consequences

A minimizing hull has minimum degree five. In fact, for any fixed hull vertex one may triangulate each incident quadrilateral with the diagonal avoiding that vertex. Its original degree then occurs in a triangulation. A four is impossible by the preceding list.

There is also a short argument for **pairwise vertex-disjoint quadrilaterals**. The diagonal-change calculation in [frames.py](frames.py) gives precisely two possible switches from word 1912. Both replace an edge incident to its unique degree-seven vertex 23, either 17–23 or 20–23. Both lead to 1911. Thus a nonsimplicial hull cannot have degree seven. Otherwise triangulate all its quadrilaterals, avoiding the degree-seven vertex. Every inserted diagonal is switchable, yet none touches that vertex.

If two quadrilaterals share a vertex, insert both incident diagonals. The resulting triangulation has a seven there, so it must be 1912. Both diagonals must be the two specified edges. To exclude this last case, the [canonical hull enumeration](../hulls.py) matches the [previous flat-facet ledger](../../refined/hulls.csv) and checks that every surviving nonsimplicial word has maximum quadrilateral incidence one. This includes the numerical exclusions in that earlier stage.

Consequently, a nonsimplicial hull with \(q\) quadrilaterals has \(12+2q\) fives and \(13-2q\) sixes by Euler's formula. If a quadrilateral has a corner of degree six, insert a diagonal through it. The resulting seven forces 1912. Another quadrilateral is impossible because its inserted diagonal would miss that vertex. A second six on the first quadrilateral is impossible too. Opposite sixes would produce two sevens, and adjacent sixes would allow a switch from 1912 back to 1912. Thus for two or three quadrilaterals **all corners have degree five**.

## Two useful labelings

Restricting the [old frame](../../refined/FRAME.md) to eleven words fixes **63 edges and 34 triangles**. The switch 15–23 to 16–22 is absent. Six independent choices remain, at most three changed from 1911.

An alternative choice uses the candidate's actual order. In the following table the seven sites are numbered from zero. The two triangles at each site are disjoint as cells from the triangles at all other sites. Up to relabeling and common reversal of cyclic orders, **at most two changes** suffice for every word.

| Site | Candidate diagonal | Replacement | Words that switch the site |
|---:|---|---|---|
| 0 | 0–3 | 2–4 | 1912 |
| 1 | 0–6 | 1–5 | 57, 59, 2464 |
| 2 | 6–14 | 5–15 | 2028 |
| 3 | 7–17 | 8–16 | 56, 57 |
| 4 | 11–18 | 10–19 | 1911, 1912, 1921 |
| 5 | 11–20 | 12–19 | 56, 2450, 2464 |
| 6 | 14–22 | 15–21 | 1320, 1921 |

The checker constructs each changed triangulation and verifies all 25 links under an explicit permutation. It also checks that no single change from 60 yields 1912. Thus two is best possible with 60 as the base. This is a combinatorial representation. The intermediate triangulations need not be Delaunay triangulations of the same point set.

Every nonempty pattern switches at least one of sites 1, 2, 4, 5 and 6. In this **specific** candidate frame, if all five corresponding candidate chords are at most .925 they are exposed by [the short-chord theorem](../../marked/README.md), so only 60 is possible. Each of these five sites occurs alone in the table. The test selects a graph and does not establish an orbit. Do not mix the two frame permutations when transporting a certificate.
