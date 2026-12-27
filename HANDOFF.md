# Thomson 25 research handoff

The [complete clean run](evidence/completeClean.log) passed. The [archive details and checksum](WORLDSTREAM.md#complete-standalone-replay) identify the exact distribution tested. This transcript postdates the ZIP and is kept separately from it.

The [global proof](finish/README.md) ends with an empty set of triangulations for a different minimizing orbit. The exact minimizer is specified by the [local theorem](local/README.md#theorem). For the proof of the global statement, use a fresh scratch path and run the [direct driver](finish/direct.sh) on an AVX-512F verification host.

~~~sh
sha256sum --strict --quiet -c SHA256SUMS
bash finish/direct.sh /tmp/thomson25-new 12
~~~

The [proof ledger](finish/ledger.csv) gives the minimum verified numerator and circumradius limit on each of the eleven final words. The checker requires a strict comparison on all 59,362 regions and requires zero survivors in complete mode. [The earlier stage](finish/earlier.py) covers another 29,071 regions. All proof inputs are supplied. Optimizers, warm starts, trial scores and private scratch files play no role in replay.

To repeat only the final eleven comparisons after their prerequisites, use the following command.

~~~sh
python -B finish/check.py --complete --jobs 12
~~~

For a smaller distribution from the full checkout, use the following on the proof host with a fresh destination. The exporter checks the source digests and repacks the two largest old shell inputs.

~~~sh
python -B finish/release.py /tmp/Thomson25-CAP.zip
~~~

The header, word and ledger checks in the lightweight handoff omit most numerical inequalities. The historical instructions below explain how to revisit intermediate stages, including the open projection leaves that led to the final approach.

## Start from a full checkout

The tested environment is 64-bit little-endian Linux, Bash, GNU coreutils, CPython 3.12.3, GCC and G++ 13.3 with C++20 and signed 128-bit integers. The [pinned packages](requirements.txt) are NumPy and python-flint. Run from the repository root.

~~~bash
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
bash handoff.sh
~~~

[The handoff check](handoff.sh) validates the checksums, checks the sets at the 37-, 25-, 19-, 13-, 12- and 11-map stages, verifies the reconstruction plans and small reference examples, reconstructs the open list from the stored numerators, and recompiles the integer verifier for one leaf. It also checks manifest coverage in a Git checkout. Expect 4,537 open regions in the original export, 1,955 in the revised export and an **open** result for the example intersection. The tally and inspection stages omit expensive numerical comparisons.

## Earlier checkpoints

| Result | Where to check |
|---|---|
| $1072208558039214/2^{42}\le E_{25}<243.812760299$ for the sum over unordered pairs | [Lower bound on 37 maps](rigorous/README.md) and [feasible candidate](local/README.md) |
| Every minimizing hull triangulation occurs among 11 cyclic words, with at most 60 hull types | [List](bridge/left.txt), [map 66](bridge/map66/README.md), [degree four](bridge/fours/README.md) and [hulls](bridge/hulls.csv) |
| Joint chord radii .47592 at the candidate and 9050, .45661 at 429 and 6066 imply the candidate orbit under the local hypotheses | [Eight-shell proof](bridge/cover/README.md) |
| A different minimizer must have normalized squared projection error $1.924<\rho<7.885$, tightened to $\rho<5.898$ on maps 59 and 60 | [Projection comparison](lens/UNION.md) with [updated cutoffs](bridge/README.md#the-remaining-distance-interval) |
| The remaining search can use 39 measured lengths and eight ordered anchor choices | [Oriented reconstruction](net/README.md) and [filter](lens/filter.py) |

The independent energy ledger uses 4,090 leaves. The projection comparison uses a different partition with 7,333 leaves. It closes 2,543 directly and 253 by the first harmonic. Of the 4,537 open regions 2,582 lie on the eight maps excluded by the eleven-word checkpoint. Map 59 accounts for 993 of the other 1,955, map 60 for 544 and the other nine maps for 418. Counts alone give no runtime estimate.

## Reproduce the results

Use a fresh scratch path for each run. The two commands below have different scopes.

**All published reductions, including graph generation**

~~~bash
run=$(mktemp -d)
bash engine/replay.sh "$run/full" 16
~~~

This is the [full driver](engine/replay.sh). The linked analytic arguments are also part of the proof. [The shorter replay](compact/CORE.md) stops at 25 maps and omits the independent energy floor. [The stored-census route](README.md#replay-the-computation) skips graph regeneration. The [Worldstream notes](WORLDSTREAM.md) and [run records](evidence/README.md) describe what was actually executed.

**From 19 maps to 11, after the 19-map stage and projection proof**

~~~bash
python -B closing/check.py --jobs 12
bash bridge/replay.sh 12
~~~

The option `--map` on `closing/check.py` verifies one map. `bridge/map66/check.py` can be run separately to check only the seventh exclusion.

**Projection partition and exact open-region export, after the mathematical prerequisites**

~~~bash
run=$(mktemp -d)
python -B lens/union.py --jobs 12 --frontier "$run/open.jsonl"
~~~

The verifier checks all 7,333 integer numerators, the auxiliary matrix tests and byte equality of the regenerated list with the decompressed [published export](lens/open.jsonl.xz). The destination must be a new file. After the new stage, `python -B bridge/frontier.py --export "$run/remaining.jsonl"` also regenerates the revised partition with tightened edge cuts and normalized bounds. To inspect the list without recomputing the integer inequalities, add the inspection flag described in [the export guide](lens/UNION.md#replay-and-export).

A [clean GitHub snapshot replay](WORLDSTREAM.md#clean-github-snapshot-replay) verified every projection numerator and matched the open list byte for byte. It took 7 min 10.465 s on 40 workers. This is a timing for the projection stage alone.

## Historical experiments with one region

~~~bash
python -B lens/leaf.py 60_1010100011 --matching 0
python -B lens/leaf.py 73_00000110111
~~~

The first command checks an open leaf against the integer ledger and the export, then tries one of its 39-length charts. The second checks a closed leaf, including its first-harmonic certificate. These checks are conditional on the preceding reductions.

For a new proposal, install SciPy only for discovery. The following example repeats the search on a known closed case.

~~~bash
python -m pip install scipy==1.18.1
python -B lens/leaf.py 73_00000110111 --fit
~~~

[The search](lens/fit_gram.py) proposes integer multipliers from the stored factors. [The single-leaf tool](lens/leaf.py) prints a proposed certificate only after the [outward matrix comparison](lens/gram.py) succeeds. Search outcomes can depend on the numerical environment. The command leaves the repository and the published list unchanged.

## Preserving coverage in further experiments

1. Read each line of [the revised compressed JSON Lines file](bridge/regions.jsonl.xz) as one region. Keys such as **60_1010100011** give the map ID and the left/right path of its binary splits. The new export already omits 66, 70, 73, 1922, 2047, 2462, 13002487 and 13201257. Map 60 is catalog 430. Use the actual word and [frame permutation](refined/FRAME.md) to move between label orders.
2. Keep all eight matching choices for a region unless an independent proof removes one. The plan indices are zero-based. The score limit for these eight choices is .976. The separate fourteen-choice proof uses .85. A chosen matching can depend on the configuration.
3. [Group identical measured intervals](lens/UNION.md#applying-the-39-length-filter) to share reconstruction across 15,640 intersections using 10,383 distinct input boxes. Keep the unmeasured cuts, projection weights and map conditions for each row. A failed trial or an open result leaves that intersection outstanding.
4. The covers of whole maps in [closing/](closing/README.md) do not use this partition. They replace all rows of a map at once, and [the steps above](#where-the-work-stopped) follow that route. A successful exclusion needs an independently checkable inequality or a complete subdivision with both closed children. A local classification can also close a region. A different minimizing orbit must be ruled out on every surviving branch.

When changing the verified partition, update the corresponding witnesses, counts, ledger, export and checks together. After reviewing and staging the intended files on Linux, refresh the root manifest from the tracked file list.

~~~bash
git ls-files -z -- . ':!SHA256SUMS' | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS
git add SHA256SUMS
git diff --cached --check
bash handoff.sh
~~~

Recheck any affected numerical stages as well. The full source is available through GitHub’s source archive for the chosen commit. To make the smaller portable archive from a clean Git clone, run the following with a new destination.

~~~bash
python -B compact/archive.py /tmp/Thomson25-core.zip
~~~
