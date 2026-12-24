# The Thomson problem for 25 points

**Partial computer-assisted proof.** Every triangulation of a minimizing hull belongs, up to relabelling, to a [list of 13 words](closing/left.txt). The [remaining comparison](lens/UNION.md) has 1,962 open regions on these maps, each with a [39-length formulation](net/README.md). **Global optimality and uniqueness of the candidate remain open.**

**[Start here for the research handoff](HANDOFF.md)** · [Latest exclusions](closing/README.md) · [Open regions](lens/open.jsonl.xz) · [Proof and replay guide](#replay-the-computation) · [Verification records](evidence/README.md)

From a fresh full checkout with the dependencies installed, run `bash handoff.sh` to check the file manifest, the stored reductions and one numerical leaf. The [single-leaf tool](lens/leaf.py) also supports checking a selected open region or trying a new first-harmonic certificate.

For the sum over unordered pairs the current rigorous interval is
$$
 243.79200068306 < E_{25} < 243.812760299 .
$$
The [candidate](local/README.md) is a certified strict local minimum with energy beginning $243.81276029876573686843843553107353839662$. It has a reflection plane, 44 triangular facets and one quadrilateral. Its triangulation also occurs at a different stationary orbit. Combinatorial classification by itself cannot finish the proof.

The [lower endpoint](rigorous/README.md) is certified by $1072208558039214/2^{42}$, leaving a gap below **.02076**. The lower-bound proof uses a separate set of trees from the following search for global classification.

## Where a different minimizer could still occur

For one matching to a reference $P$, project the three columns of $X$ onto the orthogonal complement of the column space of $P$. Divide their total squared residual by the [local entry cutoff](arcglobal/ENTRY.md) for $P$. Let $\rho$ be the smallest result over all relabelings of the four references. A different minimizing orbit must satisfy
$$
 \boxed{1<\rho(X)<7.885.}
$$
The upper limit improves to **5.898 on maps 59 and 60**. The upper bound implies joint chord distance below .969 to some reference after matching and orthogonal alignment. The [closest-chart proof](arcglobal/README.md) classifies the closed balls of radii .3444 at the candidate and 9050, and .32964 at 429 and 6066.

The [projection comparison](lens/UNION.md) partitions the 19 maps of [the previous stage](refined/README.md) into **7,333** regions. A direct projection or energy test closes 2,543 and a [first-harmonic estimate](lens/GRAM.md) closes another 253. [Excluding six maps](closing/README.md) removes 2,575 of the other 4,537. All 13 remaining maps still have open regions. The [downloadable list](lens/open.jsonl.xz), which keeps all 4,537 rows, and [export command](lens/UNION.md#replay-and-export) give the remaining cuts, matchings and exact rational bounds. [Grouping the measured intervals](lens/UNION.md#applying-the-39-length-filter) permits 24,624 distinct reconstruction boxes for the 36,296 region and matching combinations. These are counts of regions in an adaptive partition. They give no estimate of the remaining computational effort.

A separate [edge-length test](lens/CORRIDOR.md) forces the candidate orbit in a tube of half-width .036 around an infinite affine line in 69 chords in the common labels. On the candidate–9050 segment a half-width of .028 works under **any** assignment of the labels. Both statements together need 50 additional comparisons.

## Main reductions

* [Six further exclusions](closing/README.md) remove maps 70, 73, 1922, 2047, 2462 and 13201257 from the previous 19 words with 7,052 regions. This leaves 10 triangulations with only fives and sixes, two with one seven and one with one four.
* [Six full exclusions](refined/README.md) remove six of the previous 25 words using 6,448 terminal regions. The [common labelling](refined/FRAME.md) fixes **62 edges and 32 triangles**. Only seven diagonal choices vary, with at most three changes per word from catalog 8400.
* A minimizing hull has [at most three quadrilateral facets](refined/QUADS.md) and at most one vertex of degree outside five and six. Two quadrilaterals cannot share an edge. If three quadrilaterals occur they are pairwise vertex-disjoint, and the hull has only fives and sixes. The [hull ledger](refined/hulls.csv) lists 105 possible nonsimplicial hulls, giving at most 124 hulls in total.
* The [directional support estimate](globalplus/SUPPORT.md) forces every Delaunay circumradius below .5838. All Euclidean angles lie strictly between $30^\circ$ and $120^\circ$. [Stationary moments](metricplus/README.md) give $\|\sum x_i\|<.01645$ and $\|X^TX-(25/3)I\|_F<.274$. The [pointwise estimates](globalplus/RADIAL.md) include positive single-point Hessians at every label. The [spectral gap](spectral/README.md) supplies a distance-box rejection test.
* [Four retained anchors](anchors/README.md) determine four omitted charges for a suitable matching, leaving 21 unit rows modulo rotations. The same [14 ordered matchings](refined/choices.txt) suffice across all 19 maps. A [contraction on four solid balls](anchors/SOLVER.md) constructs enclosures with a residual test. [All 56 combinations](refined/LOCAL.md) of matching and reference pass local comparisons. There is also a separate [40-coordinate conformal inverse](double/INVERSE.md), using [uniform curvature above 204.9](globalplus/CURVATURE.md).
* The [alternative eight matchings](net/README.md) give 22 oriented constructions on 21 retained rows. Each takes **39 actual edge lengths** as input. Together they cover every map and matching. The [rigidity comparison](net/BOXES.md) handles simultaneous errors up to .00065 in all 39 lengths at each of the four references.
* [The Hessian estimate](globalplus/SPREAD.md) gives at least 31 positive tangent directions and a [local reduction to 16 variables](stiffness/SLICE.md) on sufficiently small rotation slices. The 16 and 39 counts apply to different parameterizations.
* [The local orbit tests](softplus/README.md) use 2,881 rectangles in two coordinates. The [partial matching theorem](completion/README.md) classifies a minimizer if 17 specified labels can be aligned to the candidate within .0400 in their joint chord norm. It imposes no conditions on the other eight points at entry.

[The remaining problem](anchors/SEARCH.md) is to cover the continuous realizations of all the surviving maps with exclusions or candidate-orbit certificates. The repository provides tests for individual boxes and proved regions. [Numerical notes](closing/NOTES.md) describe where the difficulty lies, and [rough estimates](closing/README.md#searching-the-remaining-maps) give the number of regions for each map. An [unfinished extension of the local proof](wide/README.md) to larger balls would divide these numbers by a large factor. It is not used in any result here.

## Proof chain

The [original strategy](ROUTE.md#what-carried-over-from-15-and-16) adapts the 15- and 16-point proofs. The [earlier graph arguments](PROGRESS.md) use [marked pairs](marked/README.md), [supporting planes](marked/EDGE_BOUND.md), [fan tests](fan/README.md), [valence](valence/README.md), [separators](separators/README.md), [two rings](census/README.md), [distance bounds](joint/README.md) and [short chords](short/README.md). [Complete generation](engine/README.md) and three common color tables leave 11,389 triangulations. The [seven-color comparison](metricplus/README.md) eliminates 7,326 at once, followed by 2,888 matrix tests and 137 adaptive trees, giving exactly the previous 1,038 ordered words.

[Spline prices](consistency/README.md), [frontier](frontier/README.md) and [enclosure](enclosure/README.md) give the [69-map checkpoint](RESULTS.md). The [37-map theorem](rigorous/README.md), [25-map theorem](remaining/README.md) and [six additional covers](refined/excluded.csv) give 19 words, and [six more](closing/README.md) the final list of 13. Each inequality used to exclude a graph applies on a full domain or a verified cover by closed subdomains.

The full project also includes a separate [absolute lower-bound ledger](rigorous/lower.csv), [matching and alignment](focus/GAUGE.md), [extended endpoint tests](reach/EXTENSION.md), [four-facet length bounds](rigorous/FLATS.md) and [joint fan prices](dual/README.md). The stronger graph-independent moments remove the need for the 4,090-leaf lower-bound computation when checking the reduced search domain alone.

## Smaller replay

In either the full checkout or the [compact archive](compact/CORE.md), run `bash compact/replay.sh /tmp/thomson25-core 12` with a new scratch path and the environment below. This includes graph generation, the 25-map theorem, the 39-coordinate reduction, local comparisons and the three-quadrilateral bound. It omits the six last graph exclusions, the independent energy floor and several complementary estimates. The full driver retains those results. In a full checkout, run `bash refined/replay.sh 12` after the compact replay to include the 19-map theorem, the eight matchings and the global distance bounds, and `python -B closing/check.py --jobs 12` for the last six exclusions. The independent energy floor uses the full driver or the separate [37-map calculation](rigorous/README.md). The [measured comparison](WORLDSTREAM.md#the-25-map-compact-replay) shows a 54.1% reduction in graph exclusion data from the 11,389-map checkpoint, even with 12 more maps excluded.

## Replay the computation

See [the Worldstream replay timings](WORLDSTREAM.md). A fresh machine needs Linux, little-endian 64-bit arithmetic, GCC and G++ with C++20 and signed 128-bit integers, Bash, NumPy and python-flint. Run the following from the repository root. The scratch path must be new.

```bash
sha256sum --quiet -c SHA256SUMS
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
bash engine/replay.sh /tmp/thomson25-replay 16
```

This checks the numerical hypotheses, builds the bundled plantri 5.8 with the [lookahead](engine/README.md), regenerates the 513 parts, compares the ledger and the residual words, and verifies all subsequent exclusions and the final lower bound. The proof includes the mathematical arguments in the linked modules. No network, proof assistant or optimization package is needed after the dependencies are installed. A successful replay still leaves the global optimality problem open.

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
