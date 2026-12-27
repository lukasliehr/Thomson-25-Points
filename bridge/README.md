# The eleven remaining maps

A different global minimizer of the **unordered** 25-point Coulomb energy must realize one of [eleven cyclic words](left.txt). Its distance from each of four reference orbits is bounded below by the [enlarged local theorem](cover/README.md). The [remaining partition](regions.jsonl.xz) has **1,955 open regions**. Global optimality and uniqueness of the candidate remain open. The certified energy interval is unchanged.

## What changed

| Result | Scope | Proof |
|---|---|---|
| Map 66 excluded by energy alone | 1,454 old regions, 29 revised witnesses, no new splits | [Strict bounds](map66/README.md) |
| Word 13002487 excluded | 1,280 regions. Seven enter the enlarged neighborhoods | [Degree and diagonal consequences](fours/README.md) |
| At most 60 hull types | 11 simplicial, 24 with one quadrilateral, 19 with two, six with three | [Enumeration](hulls.py) and [ledger](hulls.csv) |
| Joint chord radii .47592 at the candidate and 9050, .45661 at 429 and 6066 | Any assignment and alignment, all eight shells covered | [Quartic comparison](../wide/README.md), [reflection](shells/README.md), [completed cover](cover/README.md) |
| Three shorter chords on maps 59 and 60 | Two integer comparisons and a cyclic automorphism | [Absolute deviations from angular closure](stress/README.md) |
| Simultaneous width .045 on the 69 candidate chords in any labeling, .050 when aligned to map 60 | Candidate orbit throughout each box | [Opposite diagonals](geometry/README.md) |
| A 39-dimensional ellipsoid for each region and anchor choice | All eight matching choices, with a second 47-coordinate chart independent of the anchor inverse | [Rank and inertia](rank/README.md) |

The [map 66 check](map66/check.py) is independent of the enlarged neighborhoods. The [degree-four exclusion](fours/README.md) uses them. In particular every minimizing hull has minimum degree five. Any quadrilaterals are pairwise vertex-disjoint. In one common labeling, **two diagonal changes from the candidate suffice for every surviving triangulation**.

### Recomputing the hull count

Every triangulation obtained by switching a flat diagonal of a minimizing hull must be among the eleven words. Run the existing [simultaneous diagonal-change enumeration](../rigorous/FLATS.md) with those eleven inputs. The checker verifies the cyclic isomorphisms including reflection and the absence of shared triangles between inserted diagonals. It finds 24, 20 and six canonical nonsimplicial words with one, two and three quadrilaterals, respectively. Intersect the actual canonical hull words with [the earlier verified ledger](../refined/hulls.csv), which excludes one of the two-quadrilateral possibilities. Thus the upper bound is \(11+24+19+6=60\). No geometric realization of every listed word is asserted.

### The remaining distance interval

Use the projection \(s_{P,\pi}=\|J_{\pi P}X\|_F^2\) of [the original partition](../lens/UNION.md). With the old denominator, any different minimizing orbit satisfies
\[
 1.924 < \rho(X)<7.885,\qquad \rho(X)<5.898\quad\text{on 59 and 60}.
\]
This raises the lower limit in the **same normalization**. The four new cutoffs in order 0, 1, 429, 6066 are .21870, .21870, .20045 and .20104. Each divided by the corresponding old cutoff exceeds 1.924.

Alternatively let \(\rho_{\rm wide}\) be the minimum over all assignments using these new cutoffs. Then
\[
 1 < \rho_{\rm wide}(X)<4.094.
\]
The upper bound is **3.062 on 59** and **3.057 on 60**. For a leaf with verified integer \(m\), multiplier \(b/10^5\), and positive weights \(u_j\), [frontier.py](frontier.py) computes
\[
 q=(243.8127603-m/2^{42})\,10^5/b+600(5.1\cdot10^{-10}),\qquad
 \rho_{\rm wide}(X)<q\,\frac{\sum_j u_j}{\sum_j u_j\tau^{\rm wide}_{P_j}} .
\]
The numerator bound on the weighted projection is unchanged. The smaller displayed upper numbers arise from changing the denominator. This step uses no additional energy subdivision.

### Using the open regions

The old export retained all 4,537 open rows from 19 maps. Six whole-map exclusions remove 2,575, the strict exclusion of 66 removes five and 13002487 accounts for two. The new edge inequalities shrink continuous domains. They and the new cutoffs remove **zero additional whole leaves** of this particular partition.

| Map | Regions | Map | Regions | Map | Regions |
|---:|---:|---:|---:|---:|---:|
| 56 | 17 | 57 | 21 | 59 | 993 |
| 60 | 544 | 1320 | 4 | 1911 | 184 |
| 1912 | 68 | 1921 | 7 | 2028 | 17 |
| 2450 | 18 | 2464 | 82 | | |

The [compressed JSON Lines file](regions.jsonl.xz) keeps the old fields and absolute projection data, adds the rational field `wide_bound`, intersects the three short-edge restrictions as closed necessary bounds, and recomputes the 39-length plans. The strict edge theorems permit keeping endpoints for interval coverage. The 15,640 region and matching combinations use 10,383 distinct measured boxes. The [existing interval filter](../lens/filter.py) recognizes these records and applies the larger radii and the additional 69-chord tests. Records without `wide_bound` keep the old hypotheses.

The [ellipsoid chart](rank/README.md) uses tangent coordinates rather than the measured lengths. The volume of each 39-dimensional ellipsoid on maps 59 and 60 is below \(6\cdot10^{-7}\) and \(2.5\cdot10^{-6}\), respectively, times that of one 39-ball of radius .836. These Euclidean comparisons in the respective charts do not estimate the number of branches or the runtime. In particular the 39D unit ball after rescaling still has to be covered. The unit-ball chart and the projection export can be used together as follows.

~~~python
from bridge.frontier import frontier, chart_tasks
from bridge.rank.box import Chart

tasks = chart_tasks(frontier())
task = next(t for t in tasks if t[0]["leaf"] == "60_1010100011")
chart = Chart(task, 0)
# chart.test(box) accepts 39 Arb intervals in unit-ball coordinates.
# A global proof must still cover every compatible matching.
~~~

## Replay and evidence

Run from the root on the verification host with [the standard dependencies](../requirements.txt). The full proof driver [advance.sh](../advance.sh) calls this stage after the older results. For a replay starting from the 13-map checkpoint and the verified projection export use the first command. The second regenerates the revised partition from the old numerical ledger and requires byte equality. Its output path must be new.

~~~sh
bash bridge/replay.sh 12
python -B bridge/frontier.py --export /tmp/thomson25-remaining.jsonl
~~~

The [Worldstream records](evidence/README.md) describe the separate completed runs. The two outer archives can be [repacked](cover/README.md#verification) to keep 52 of 128 records. Including the additional matrix and seven rows, the outer matrix archives and their new pair data take **41,383,514 bytes**, 52.9% smaller than the original 87,905,364 bytes. This comparison excludes the six unchanged shells, common code and common majorants.

## What remains

The original 59 and 60 maps account for 1,537 open leaves. A promising next search is to impose the three proved edge bounds before fitting and combine the linear absolute-value and two-sided diagonal prices with the new cutoffs. Each new price is a sum of face and pair functions with nonnegative total on an actual realization. They may therefore be added simultaneously, preserving three-variable face maxima. Their measured gains in separate fits cannot simply be added. A proof still needs the recomputed joint maxima and a certified cover. A useful separate strategy is to branch on only a few of the longest ellipsoid axes and control the other coordinates by a verified positive matrix.
