# The Thomson problem for 25 points

**Partial computer-assisted proof. The global search has been reduced to 37 triangulations.** For the sum of the 300 unordered reciprocal chords on the unit sphere, the checked interval is
$$
243.79001030647 < E_{25} < 243.812760299.
$$
The [candidate](local/README.md) is a certified strict local minimum with energy beginning $243.81276029876573686843843553107353839662$. It has a reflection plane, 44 triangular facets and one quadrilateral. Its global optimality and uniqueness remain open.

Start with [the 37-map theorem](rigorous/README.md), [the remaining cyclic words](rigorous/left.txt) and [the lower bound for each map](rigorous/lower.csv). Each word represents a continuous realization problem. The [comparison with the 15- and 16-point proofs](ROUTE.md#what-carried-over-from-15-and-16) explains the original strategy.

## What has been proved

* The [graph of chords shorter than .925](short/README.md) is three-connected and has at most three vertices of degree three. Its [face and edge budgets](link/README.md) apply before any large enumeration.
* The [initial proofs](PROGRESS.md) use [marked pairs](marked/README.md), [supporting planes](marked/EDGE_BOUND.md), [fan tests](fan/README.md), [three empty caps](valence/README.md), [separators](separators/README.md), [two rings](census/README.md) and [stronger distance bounds](joint/README.md). [Complete generation](engine/README.md), [color tables](bulk/README.md), [a further table](stronger/README.md), [matrix witnesses](fast/README.md) and [adaptive interval checks](cells/README.md) leave a checkpoint of 1,038 maps.
* [Spline prices](consistency/README.md) and complete interval trees in [frontier](frontier/README.md) and [enclosure](enclosure/README.md) give the [69-map checkpoint](RESULTS.md). The [next 32 exclusions](rigorous/closed.csv) use 4,995 leaves. The separate lower-bound proof covers the last 37 maps in 4,048 leaves.
* Each triangulation differs by at most two diagonal flips from catalog 430 or 8400. The [path ledger](rigorous/paths.txt) gives the relabelings. There is at most one four and one seven. They are adjacent if both occur. Each four has all remaining neighbors of degree six. The graph diameter is four.
* The [actual hull](flips/README.md) has only triangles and at most four quadrilateral facets. With four quadrilaterals there are at most [six unsplit maps](rigorous/FLATS.md) and the sum of their eight diagonal lengths is below 8.461.
* The [new inertia estimate](rigorous/INERTIA.md) and [alignment calculation](focus/README.md) give a labeling and orthogonal transformation with root mean square chord displacement below .275 from a fixed rational candidate reference. On graphs 430 and 429 each individual displacement in this alignment is below .566. A [uniform chart](focus/GAUGE.md) gives individual displacements below .58 in the optimal rotation gauge on **all 37 maps**.
* The [local comparisons](reach/README.md) cover the radius-.081 neighborhood of a segment of dot vectors and the radius-.053 neighborhood of a triangle. On 430 an [infinite line test](reach/EXTENSION.md) has radius .054. A [joint bound on six faces](dual/README.md) verifies a gain above .008158 for a fixed witness. Extending such gains to all remaining cells requires further proof.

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
