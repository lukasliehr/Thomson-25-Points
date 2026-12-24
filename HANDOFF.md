# Thomson 25 research handoff

**Status — partial computer-assisted proof.** A strict local minimum is certified. Global optimality and uniqueness up to relabeling and orthogonal transformations are open. A [resumable search](closing/README.md#searching-the-remaining-maps) is ready for ten of the 16 remaining maps. The other six need a stronger comparison first.

Use [the main overview](README.md) for the proof chain, [the open-region data](lens/open.jsonl.xz) for the next search and [the remaining inequality](anchors/SEARCH.md) for the mathematical target. Everything needed to check the published results is in this repository apart from the listed system and Python dependencies. The checkout needs no prior working directory, private server data or optimizer output.

## Start from a full checkout

The tested environment is 64-bit little-endian Linux, Bash, GNU coreutils, CPython 3.12.3, GCC and G++ 13.3 with C++20 and signed 128-bit integers. The [pinned packages](requirements.txt) are NumPy and python-flint. Run from the repository root.

~~~bash
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
bash handoff.sh
~~~

[The handoff check](handoff.sh) validates the checksums, checks the sets at the 37-, 25-, 19- and 16-map stages, verifies the reconstruction plans and small reference examples, reconstructs the open list from the stored numerators, and recompiles the integer verifier for one leaf. It also checks manifest coverage in a Git checkout. Expect 4,537 open regions in the export and an **open** result for the example intersection. The tally and inspection stages omit expensive numerical comparisons.

## What has been proved

| Result | Where to check |
|---|---|
| $1072208558039214/2^{42}\le E_{25}<243.812760299$ for the sum over unordered pairs | [Lower bound on 37 maps](rigorous/README.md) and [feasible candidate](local/README.md) |
| Every minimizing hull triangulation occurs among 16 cyclic words | [Final list](closing/left.txt), [last three exclusions](closing/README.md) and [the 19-map stage](refined/README.md) |
| Joint chord radii .3444 at the candidate and 9050, .32964 at 429 and 6066 imply the candidate orbit under the local hypotheses | [Four-reference proof](arcglobal/README.md) |
| A different minimizer must have normalized squared projection error $1<\rho<7.885$, tightened to $\rho<5.898$ on maps 59 and 60 | [Projection comparison](lens/UNION.md) and [253 additional exclusions](lens/GRAM.md) |
| The remaining search can use 39 measured lengths and eight ordered anchor choices | [Oriented reconstruction](net/README.md) and [filter](lens/filter.py) |

The independent energy ledger uses 4,090 leaves. The projection comparison uses a different partition with 7,333 leaves. It closes 2,543 directly and 253 by the first harmonic. Of the 4,537 open regions 315 lie on the three maps excluded since then. Map 73 accounts for 2,239 of the other 4,222, map 59 for 993, map 60 for 544 and the other 13 maps for 446. Counts alone give no runtime estimate.

## Reproduce the results

Use a fresh scratch path for each run. The two commands below have different scopes.

**All published reductions, including graph generation**

~~~bash
run=$(mktemp -d)
bash engine/replay.sh "$run/full" 16
~~~

This is the [full driver](engine/replay.sh). The linked analytic arguments are also part of the proof. [The shorter replay](compact/CORE.md) stops at 25 maps and omits the independent energy floor. [The stored-census route](README.md#replay-the-computation) skips graph regeneration. The [Worldstream notes](WORLDSTREAM.md) and [run records](evidence/README.md) describe what was actually executed.

**The last three exclusions, after the 19-map stage**

~~~bash
python -B closing/check.py --jobs 12
~~~

The option `--map` verifies one map, so that the maps can run at the same time.

**Projection partition and exact open-region export, after the mathematical prerequisites**

~~~bash
run=$(mktemp -d)
python -B lens/union.py --jobs 12 --frontier "$run/open.jsonl"
~~~

The verifier checks all 7,333 integer numerators, the auxiliary matrix tests and byte equality of the regenerated list with the decompressed [published export](lens/open.jsonl.xz). The destination must be a new file. To inspect the list without recomputing the integer inequalities, add the inspection flag described in [the export guide](lens/UNION.md#replay-and-export).

A [clean GitHub snapshot replay](WORLDSTREAM.md#clean-github-snapshot-replay) verified every projection numerator and matched the open list byte for byte. It took 7 min 10.465 s on 40 workers. This is a timing for the projection stage alone.

## Resume with one region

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

## Preserve coverage when continuing

1. Read each line of [the compressed JSON Lines file](lens/open.jsonl.xz) as one region. Keys such as **60_1010100011** give the map ID and the left/right path of its binary splits. Skip the rows of maps 1922, 2047 and 13201257, which are excluded. Map 60 is catalog 430. Use the actual word and [frame permutation](refined/FRAME.md) to move between label orders.
2. Keep all eight matching choices for a region unless an independent proof removes one. The plan indices are zero-based. The score limit for these eight choices is .976. The separate fourteen-choice proof uses .85. A chosen matching can depend on the configuration.
3. [Group identical measured intervals](lens/UNION.md#applying-the-39-length-filter) to share reconstruction across 36,296 intersections using 24,624 distinct input boxes. Keep the unmeasured cuts, projection weights and map conditions for each row. A failed trial or an open result leaves that intersection outstanding.
4. Two calculations come next. For maps 73, 70, 2462, 66, 1912, 2028, 13002487, 56, 2450 and 2464, run [the search over whole maps](closing/README.md#searching-the-remaining-maps). For maps 60, 59, 1911, 1320, 57 and 1921, first strengthen the comparison near the certified balls. [The numerical notes](closing/NOTES.md#size-of-the-search) list the options measured so far. A larger radius in [the local proof](arcglobal/README.md) has the largest estimated effect. A successful exclusion needs an independently checkable inequality or a complete subdivision with both closed children. A local classification can also close a region. A different minimizing orbit must be ruled out on every surviving branch.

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
