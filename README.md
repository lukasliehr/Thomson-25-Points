# The Thomson problem for 25 points

**Partial computer-assisted proof.** Every triangulation of a minimizing hull belongs to [25 explicit maps](remaining/left.txt). There is also a graph-independent inverse estimate for the missing point of a configuration, giving a [42-coordinate reduction](center/OMIT.md). For the sum over unordered pairs,
$$
243.79001030647 < E_{25} < 243.812760299 .
$$

The [candidate](local/README.md) is a certified strict local minimum with energy beginning $243.81276029876573686843843553107353839662$. It has a reflection plane, 44 triangular facets and one quadrilateral. **Its global optimality and uniqueness remain open.** A map is a continuous realization problem and may contain several stationary orbits.

## Main reductions

* [The latest exclusion theorem](remaining/README.md) removes 12 of the preceding 37 words. The 25 left include 14 with degrees five and six only, seven with one seven and four with one four. **No four and seven coexist.** All but one word are within two flips of catalog 8400. With four quadrilateral facets there are at most three [unsplit hulls](remaining/hulls.csv).
* Two [small stationary comparisons](metricplus/README.md) give $\|\sum x_i\|<.01645$ and $\|X^TX-(25/3)I\|_F<.274$ without any enumeration. A [spectral gap](spectral/README.md) isolates the three coordinate directions in the inverse-cube stress matrix and supplies a distance-box rejection test.
* [Conformal centering](center/README.md) gives a global 44-dimensional chart by uniform convexity and a contraction. In a separate [42-dimensional formulation](center/OMIT.md), delete one endpoint of a short chord. The conformal class of the other 24 points, with the retained anchor specified, determines at most one minimizing orbit. [The bounded normalization](center/DOMAIN.md) needs 21 complex coordinates with modulus below 5.43, or two choices of anchor and modulus below 3.43.
* [Local curvature](stiffness/README.md) allows one to eliminate at least 25 directions **locally** on a sufficiently small rotation slice. This leaves at most 22 local parameters. The local count and global 42-coordinate reduction apply to different charts.
* The [stereographic bounds](chartplus/README.md) give direct comparisons around the candidate and three near competitors. There are also [single affine tests](chartplus/LINEAR.md), [Gram box tests](chartplus/BOXES.md) and [stopping balls in the reduced coordinates](center/OMIT.md#stopping-balls-for-entire-regions-of-the-shape-space).

## Proof chain

The [original strategy](ROUTE.md#what-carried-over-from-15-and-16) adapts the 15- and 16-point proofs. The [earlier graph arguments](PROGRESS.md) use [marked pairs](marked/README.md), [supporting planes](marked/EDGE_BOUND.md), [fan tests](fan/README.md), [valence](valence/README.md), [separators](separators/README.md), [two rings](census/README.md), [distance bounds](joint/README.md) and [short chords](short/README.md). [Complete generation](engine/README.md) and three common color tables leave 11,389 triangulations. The [seven-color comparison](metricplus/README.md) eliminates 7,326 at once, followed by 2,888 matrix tests and 137 adaptive trees, giving exactly the previous 1,038 ordered words.

[Spline prices](consistency/README.md), [frontier](frontier/README.md) and [enclosure](enclosure/README.md) give the [69-map checkpoint](RESULTS.md). The [37-map theorem](rigorous/README.md) and [latest covers](remaining/excluded.csv) then give the final list. Each inequality used to exclude a graph applies on a full domain or a verified cover by closed subdomains.

The full project also includes a separate [absolute lower-bound ledger](rigorous/lower.csv), [matching and alignment](focus/GAUGE.md), [extended endpoint tests](reach/EXTENSION.md), [four-facet length bounds](rigorous/FLATS.md) and [joint fan prices](dual/README.md). The stronger graph-independent moments remove the need for the 4,048-leaf lower-bound computation when checking the reduced search domain alone.

## Smaller replay

In either the full checkout or the [compact archive](compact/CORE.md), run `bash compact/replay.sh /tmp/thomson25-core 12` with a new scratch path and the environment below. This includes graph generation, the 25-map theorem, the 42-coordinate reduction and the local comparisons used by that chart. It omits the independent energy floor and several complementary estimates. The full driver retains those results. The [measured comparison](WORLDSTREAM.md#the-25-map-compact-replay) shows a 54.1% reduction in graph exclusion data from the 11,389-map checkpoint, even with 12 more maps excluded.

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
