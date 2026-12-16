# The Thomson problem for 25 points

**A partial computer-assisted proof with 69 remaining maps.** For the sum of the 300 unordered reciprocal chords on the unit sphere, the checked interval is
$$
243.78020327969 < E_{25} < 243.812760299.
$$
The [candidate](local/README.md) is a strict local minimum with energy beginning $243.81276029876573686843843553107353839662$. It has one reflection plane, 44 triangular facets and one quadrilateral. Its global optimality and uniqueness are still open.

Start with [the new results and proof guide](RESULTS.md), [the 69 remaining cyclic words](enclosure/left.txt) and [the lower bound for each map](enclosure/lower.csv). Each word stands for a continuous realization problem. The [comparison with the 15- and 16-point proofs](ROUTE.md#what-carried-over-from-15-and-16) explains the original strategy. The 18-point repository was skipped as requested.

## What has been proved

* [The graph of chords shorter than .925](short/README.md) is three-connected and has at most three vertices of degree three. Its [face and edge budgets](link/README.md) apply before any large enumeration.
* The [initial proofs](PROGRESS.md) use [marked pairs](marked/README.md), [supporting planes](marked/EDGE_BOUND.md), [fan tests](fan/README.md), [three empty caps](valence/README.md), [separators](separators/README.md), [two rings](census/README.md) and [stronger distance bounds](joint/README.md). [Complete generation](engine/README.md), [color tables](bulk/README.md), [a further table](stronger/README.md), [matrix witnesses](fast/README.md) and [adaptive interval checks](cells/README.md) leave a checkpoint of 1,038 maps.
* [Spline prices](consistency/README.md) and complete interval trees in [frontier](frontier/README.md) and [enclosure](enclosure/README.md) eliminate 969 of those 1,038 maps at the candidate cutoff. Each remaining triangulation has **at most one vertex of degree four and one of degree seven**. They are adjacent if both occur. Each four has all remaining neighbors of degree six. The graph diameter is four.
* [Changing flat diagonals](flips/README.md) shows that the true convex hull has only triangles and at most four quadrilateral facets. Each remaining triangulation shares at least 66 edges up to relabeling with the candidate triangulation. Three templates suffice to obtain at least 67 common edges.
* [Four enlarged stopping regions](tube/README.md) cover the segment joining the two reference dot vectors for the candidate and a nearby saddle, and neighborhoods of two further saddles. A separate [force correction](forces/README.md) excludes a region that its underlying uncorrected price envelope cannot exclude. The [binary-state calculation](patterns/README.md) and [earlier diagnostics](PROGRESS.md) show how much localization remains.

The [extended local tests](reach/README.md) cover a radius-.081 neighborhood of the segment joining the first two dot vectors and a radius-.053 neighborhood of the triangle extending to the 429 reference. A separate [conditional proof](facets/README.md) restricts all eight diagonals if there are four quadrilateral facets.

The [localization calculation](focus/README.md) now gives a permutation and orthogonal alignment with root mean square chord displacement below .275 from the rational candidate reference for every remaining map. [Joint pricing around a vertex](dual/README.md) verifies a gain of more than .008158 for one fixed witness on the six incident faces. This gain is specific to that comparison.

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

The [last script](advance.sh) checks the new stages after the 1,038-map checkpoint. It can be run separately when the earlier proof has been verified. The options named `--tally` omit numerical tests. They are only for inspecting set operations. See [the smaller replay](SMALL.md) for a compact alternative stopping at 11,389 graphs. [Optional discovery dependencies](requirements-search.txt) are used only for experiments. Fits and penalty trials never remove a graph.

## Interpreting the IDs

The high-branch and mixed-branch columns have different origins. Their numeric IDs happen to be disjoint **on the 1,038-map checkpoint**, which is checked. The [degree-5/6 catalog](graphs/fullerenes.txt) uses another numbering. The [permutation file](fast/mapping.csv) links the two. The candidate is catalog 430, high ID 60. The other reference maps 429 and 6066 are high IDs 59 and 1320. Use the actual cyclic words when transferring a certificate.
