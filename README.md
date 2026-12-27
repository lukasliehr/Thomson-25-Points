# The Thomson problem for 25 points

**Computer-assisted proof of global optimality and uniqueness.** For 25 unit vectors in three dimensions, the unordered Coulomb sum
\[
  E(X)=\sum_{1\le i<j\le25}\frac{1}{\|x_i-x_j\|}
\]
is minimized by the [certified configuration](local/README.md#theorem), uniquely up to an orthogonal transformation and a permutation of the points. The minimum begins

~~~text
243.81276029876573686843843553107353839662123862890472612656643511514683677063252552
~~~

These are 80 decimal places truncated. The exact configuration is the unique critical orbit in the specified neighborhood of the [rational center](local/center.txt). [Approximate Cartesian coordinates](local/points.txt) are available for numerical work. Its hull has 44 triangles, one quadrilateral and 68 edges. Its only nonidentity symmetry is a reflection.

**[Complete clean replay](evidence/completeClean.log)** · [Proof and verifier](finish/README.md) · [Final ledger](finish/ledger.csv) · [Reproduction and assumptions](WORLDSTREAM.md#complete-standalone-replay)

The proof passed from a clean extraction of the 558-input standalone archive on Worldstream on 27 December 2026. The complete timed command took 32 minutes 26 seconds on at most 16 logical CPUs.

## Proof at a glance

1. A minimizing configuration exists and is stationary. Separation and support imply that its convex hull can be triangulated within the geometric hypotheses of the [exhaustive graph search](engine/README.md). [Regeneration on Worldstream](finish/evidence/fresh.log) matched 513 parts comprising 345,352,840 scored triangulations. The universal and [seven-color comparisons](metricplus/README.md), followed by matrix and adaptive tests, leave 1,038 words.
2. Suppose a different minimizing orbit exists. It must miss **every** certified neighborhood under **every** assignment. [The enlarged local proof](bridge/weak/OUTER.md) reaches joint chord radii .56588 at the candidate and 9050, and .54363 at 429 and 6066. The four associated projection tests turn this information into simultaneous affine inequalities on the 300 pair products.
3. [The earlier covers](finish/earlier.py) use 29,071 terminal regions to remove 1,027 words. On the final eleven, combine [absolute deviations from angular closure](bridge/angfast/README.md), [opposite chords](bridge/geometry/README.md), positive harmonic squares and transfer of shared-edge prices. All numerical maximizations in one box have at most three variables.
4. The [complete final covers](finish/ledger.csv) verify 59,362 terminal regions, including 8,755 on 59 and 18,629 on 60, the candidate's own triangulation. Each lower bound contradicts the existence of a **different** minimizer in the box. [The checked remainder](finish/left.txt) is empty. Existence now gives the claimed minimum, and the same argument gives uniqueness.

The [proof and verifier guide](finish/README.md) contains the implication, arithmetic conventions and coverage tests. [Run the direct proof](#replay-the-computation) from a new scratch directory. The [handoff](HANDOFF.md) explains how to inspect the data and reproduce the research. This is a computer-assisted mathematical argument. Its dependencies include the completeness of plantri 5.8, the supplied pruning arguments and the documented arithmetic assumptions. Independent review remains valuable.

## Reading the research history

The remaining sections record intermediate results. References to open regions in older modules describe the state after those stages. The final proof bypasses the independent energy floor, the old projection partition and several auxiliary reductions. A separate [37-variable representation](bridge/ell/README.md) recovers five omitted charges from twenty retained ones.

## Projection estimates at the earlier eleven-word checkpoint

For one matching to a reference $P$, project the three columns of $X$ onto the orthogonal complement of the column space of $P$. Divide their total squared residual by the [local entry cutoff](arcglobal/ENTRY.md) for $P$. Let $\rho$ be the smallest result over all relabelings of the four references. A different minimizing orbit must satisfy
$$
 \boxed{1.924<\rho(X)<7.885.}
$$
The upper limit improves to **5.898 on maps 59 and 60**. The upper bound implies joint chord distance below .969 to some reference after matching and orthogonal alignment. The [completed eight-shell proof](bridge/cover/README.md) classifies the closed balls of radii **.47592 at the candidate and 9050** and **.45661 at 429 and 6066**. Renormalizing with the enlarged projection cutoffs gives $1<\rho_{\rm wide}<4.094$, with upper bounds 3.062 and 3.057 on 59 and 60.

The [projection comparison](lens/UNION.md) partitions 19 maps into 7,333 regions. A direct projection or energy test closes 2,543 and a [first-harmonic estimate](lens/GRAM.md) closes another 253. [Six exclusions](closing/README.md) remove 2,575 of the other 4,537. [Map 66](bridge/map66/README.md) accounts for five more and [13002487](bridge/fours/README.md) for two. The [updated export](bridge/regions.jsonl.xz) has **1,955** rows, 15,640 region and matching combinations, and 10,383 distinct measured boxes. Reproduce it with [the frontier checker](bridge/frontier.py). All 11 maps still have open regions, including 993 on 59 and 544 on 60.

A separate [edge-length test](lens/CORRIDOR.md) forces the candidate orbit in a tube of half-width .036 around an infinite affine line in 69 chords in the common labels. On the candidate–9050 segment a half-width of .028 works under **any** assignment of the labels. Both statements together need 50 additional comparisons. At the candidate alone, [two opposite-diagonal comparisons](bridge/geometry/README.md) give half-width .045 in any labeling or .050 in matching map-60 labels.

## Earlier reductions

* The [map 66 proof](bridge/map66/README.md) gives strict energy contradictions on 1,454 regions without local entry. The [1,280-region comparison](bridge/fours/README.md) removes the only remaining degree-four word. Of the eleven survivors, ten have degrees five and six only. The last, 1912, has one seven. An [absolute-value inequality](bridge/stress/README.md) gives three additional short chords on 59 and 60.
* [Six further exclusions](closing/README.md) remove maps 70, 73, 1922, 2047, 2462 and 13201257 from the previous 19 words with 7,052 regions. This gives the 13-word checkpoint.
* [Six full exclusions](refined/README.md) remove six of the previous 25 words using 6,448 terminal regions. Restricting the [common labelling](refined/FRAME.md) to eleven words fixes **63 edges and 34 triangles**. In [a second labeling](bridge/fours/README.md#two-useful-labelings), every word differs from the candidate by at most two diagonal changes.
* A minimizing hull has [at most three quadrilateral facets](refined/QUADS.md), now known to be pairwise vertex-disjoint. All vertices have degree at least five. A seven can occur only on the simplicial word 1912. The [new hull ledger](bridge/hulls.csv) has 49 possible nonsimplicial hulls, giving at most **60 hulls in total**.
* The [directional support estimate](globalplus/SUPPORT.md) forces every Delaunay circumradius below .5838. All Euclidean angles lie strictly between $30^\circ$ and $120^\circ$. [Stationary moments](metricplus/README.md) give $\|\sum x_i\|<.01645$ and $\|X^TX-(25/3)I\|_F<.274$. The [pointwise estimates](globalplus/RADIAL.md) include positive single-point Hessians at every label. The [spectral gap](spectral/README.md) supplies a distance-box rejection test.
* [Four retained anchors](anchors/README.md) determine four omitted charges for a suitable matching, leaving 21 unit rows modulo rotations. The same [14 ordered matchings](refined/choices.txt) suffice across all 19 maps. A [contraction on four solid balls](anchors/SOLVER.md) constructs enclosures with a residual test. [All 56 combinations](refined/LOCAL.md) of matching and reference pass local comparisons. There is also a separate [40-coordinate conformal inverse](double/INVERSE.md), using [uniform curvature above 204.9](globalplus/CURVATURE.md).
* The [alternative eight matchings](net/README.md) give 22 oriented constructions on 21 retained rows. Each takes **39 actual edge lengths** as input. Together they cover every map and matching. The [rigidity comparison](net/BOXES.md) handles simultaneous errors up to .00065 in all 39 lengths at each of the four references.
* [The Hessian estimate](globalplus/SPREAD.md) gives at least 31 positive tangent directions and a [local reduction to 16 variables](stiffness/SLICE.md) on sufficiently small rotation slices. The 16 and 39 counts apply to different parameterizations.
* [The local orbit tests](softplus/README.md) use 2,881 rectangles in two coordinates. The [partial matching theorem](completion/README.md) classifies a minimizer if 17 specified labels can be aligned to the candidate within .0400 in their joint chord norm. It imposes no conditions on the other eight points at entry.

[The original remaining problem](anchors/SEARCH.md) was to cover the continuous realizations of all the surviving maps with exclusions or candidate-orbit certificates. The repository provides tests for individual boxes and proved regions. [Numerical notes](closing/NOTES.md) describe where the difficulty lies, and [rough estimates](closing/README.md#searching-the-remaining-maps) give the number of regions for each map. The [ellipsoids](bridge/rank/README.md) greatly reduce tangent volume per chart. Neither volume nor region counts predict the remaining computation.

## Proof chain

The [original strategy](ROUTE.md#what-carried-over-from-15-and-16) adapts the 15- and 16-point proofs. The [earlier graph arguments](PROGRESS.md) use [marked pairs](marked/README.md), [supporting planes](marked/EDGE_BOUND.md), [fan tests](fan/README.md), [valence](valence/README.md), [separators](separators/README.md), [two rings](census/README.md), [distance bounds](joint/README.md) and [short chords](short/README.md). [Complete generation](engine/README.md) and three common color tables leave 11,389 triangulations. The [seven-color comparison](metricplus/README.md) eliminates 7,326 at once, followed by 2,888 matrix tests and 137 adaptive trees, giving exactly the previous 1,038 ordered words.

[Spline prices](consistency/README.md), [frontier](frontier/README.md) and [enclosure](enclosure/README.md) give the [69-map checkpoint](RESULTS.md). The [37-map theorem](rigorous/README.md), [25-map theorem](remaining/README.md) and [six additional covers](refined/excluded.csv) give 19 words. [Six more exclusions](closing/README.md) leave 13, [the strict comparison](bridge/map66/README.md) leaves 12 and [the final cover](bridge/fours/README.md) leaves 11. Each inequality used to exclude a graph applies on a full domain or a verified cover by closed subdomains.

The full project also includes a separate [absolute lower-bound ledger](rigorous/lower.csv), [matching and alignment](focus/GAUGE.md), [extended endpoint tests](reach/EXTENSION.md), [four-facet length bounds](rigorous/FLATS.md) and [joint fan prices](dual/README.md). The stronger graph-independent moments remove the need for the 4,090-leaf lower-bound computation when checking the reduced search domain alone.

## Smaller replay

In either the full checkout or the [compact archive](compact/CORE.md), run `bash compact/replay.sh /tmp/thomson25-core 12` with a new scratch path and the environment below. This includes graph generation, the 25-map theorem, the 39-coordinate reduction, local comparisons and the three-quadrilateral bound. It omits the subsequent graph exclusions, the independent energy floor and several complementary estimates. The full driver retains those results. In a full checkout, run `bash refined/replay.sh 12` after the compact replay to include the 19-map theorem, the eight matchings and the global distance bounds, and `python -B closing/check.py --jobs 12` for the 13-map stage. Then run `bash bridge/replay.sh 12` for the [11-map stage](bridge/README.md). The independent energy floor uses the full driver or the separate [37-map calculation](rigorous/README.md). The [measured comparison](WORLDSTREAM.md#the-25-map-compact-replay) shows a 54.1% reduction in graph exclusion data from the 11,389-map checkpoint, even with 12 more maps excluded.

## Replay the computation

Use the [shorter route through the final comparisons](finish/README.md) on an AVX-512F proof host. See [the Worldstream replay timings](WORLDSTREAM.md) for earlier stages. A fresh machine needs Linux, little-endian 64-bit arithmetic, GCC and G++ with C++20 and signed 128-bit integers, Bash, NumPy and python-flint. Run the following from the repository root. The scratch path must be new.

```bash
sha256sum --quiet -c SHA256SUMS
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
bash finish/direct.sh /tmp/thomson25-replay 16
```

This checks the numerical hypotheses, builds the bundled plantri 5.8 with the [lookahead](engine/README.md), regenerates the 513 parts, compares the ledger and the residual words, and checks both the local arguments and all remaining exclusion trees. The proof includes the mathematical arguments in the linked modules. No network, proof assistant or optimization package is needed after the dependencies are installed. Use the final line of the complete driver to judge success. Several earlier programs report what their individual checks leave open.

For a replay starting from the **stored** census, use these commands with an activated environment.

```bash
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python -B verify.py --research
python -B engine/account.py --jobs 12
python -B patterns/layout.py
python -B patterns/audit.py
python -B patterns/conditional.py
bash advance.sh 12
```

The [last script](advance.sh) checks the stages after the 1,038-map checkpoint. It omits the superseded 69-map lower bound, which can still be reproduced with `python -B enclosure/check.py --jobs 12`. It can be run separately when the earlier proof has been verified. The options named `--tally` omit numerical tests. They are only for inspecting set operations. See [the smaller replay](SMALL.md) for a compact alternative stopping at 11,389 graphs. [Optional discovery dependencies](requirements-search.txt) are used only for experiments. Fits and penalty trials never remove a graph.

## Interpreting the IDs

The high-branch and mixed-branch columns have different origins. Their numeric IDs happen to be disjoint **on the 1,038-map checkpoint**, which is checked. The [degree-5/6 catalog](graphs/fullerenes.txt) uses another numbering. The [permutation file](fast/mapping.csv) links the two. The candidate is catalog 430, high ID 60. The other reference maps 429 and 6066 are high IDs 59 and 1320. Use the actual cyclic words when transferring a certificate.
