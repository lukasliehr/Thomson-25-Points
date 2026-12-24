# Thomson 25 research handoff

**Status — partial computer-assisted proof.** A strict local minimum is certified. Global optimality and uniqueness up to relabeling and orthogonal transformations are open. **13 maps remain.** Work stopped on 25 December 2026 at a clean point. [What to do next](#where-the-work-stopped) is listed in order below.

Use [the main overview](README.md) for the proof chain, [the search over whole maps](closing/README.md) for the current method and [the remaining inequality](anchors/SEARCH.md) for the mathematical target. Everything needed to check the published results is in this repository apart from the listed system and Python dependencies. The checkout needs no prior working directory, private server data or optimizer output.

## Where the work stopped

The plan is to exclude the remaining maps one at a time with [covers by regions](closing/README.md#what-is-checked). On every region the energy exceeds $U$ or a ball around a reference applies. Two things decide the cost: the size of the balls and the time for one region.

1. **Finish the larger balls.** [wide/](wide/README.md) extends the local proof from radius .3444 to .4759. Six of its eight shells are complete. The outer shells at the candidate and at 9050 have about 40 open spots each, and [the commands to continue](wide/README.md#6-finishing-the-proof) start from the stored certificates. Expect several hours on eight processors. Nothing may use these balls before that. Map 66 is excluded as soon as they are proved, by [a cover that is already here](wide/local66.xz).
2. **Write a faster verifier.** A region now takes two to three processor seconds to find and 7 to 12 to verify. [The notes](closing/NOTES.md#what-limits-the-search-now) contain a design that should reduce the second number by a factor of a hundred. Without it the large maps cannot be checked in reasonable time.
3. **Close maps 1912, 2028, 13002487, 56, 2450 and 2464** with `closing/search/search.py WORK ID --wide`. The [estimates](closing/README.md#searching-the-remaining-maps) are 1,000 regions for 13002487, 6,500 for 56, 11,000 for 2464, 22,000 for 2028, 28,000 for 1912 and 49,000 for 2450. Ten thousand regions take 6 to 8 processor hours to find and, with the present verifier, 20 to 33 to check.
4. **Estimate, then close, maps 57, 1921, 1320, 1911, 60 and 59.** Map 57 needs about 35,000 regions. The numbers for the other five range up to a million and come from very few samples. Improve them with [probe.py](closing/search/probe.py) before a long run. If the totals are too large, take the further step to radius .508 [sketched in wide/](wide/README.md#6-finishing-the-proof) first.
5. **Decide how to store large covers.** At 6.5 kB for each region a million regions do not fit in this repository. [The notes](closing/NOTES.md#what-limits-the-search-now) mention two ways out.

No program is running. The working data of the interrupted runs are in `~/n25-claude` on the machine `xeonhetzner`. **None of it is needed**, and everything can be recomputed from this repository. It can save time there:

| Directory | Contents | How to continue |
|---|---|---|
| `p1/w1912` | 2,563 closed and 62 open regions of map 1912 with the larger balls | `closing/search/search.py ~/n25-claude/p1 1912 --wide` |
| `r1/w59`, `w60`, `w1911`, `w1320`, `w1921` | first levels of the five hardest maps with the larger balls | the same with `~/n25-claude/r1` |
| `twide/w13002487`, `w56`, `w2464`, `w2028`, `w57`, `w2450` | first levels of six more maps from the random descents | the same with `~/n25-claude/twide` |
| `wide/` | working files of the larger balls, certificates `TAG_c*.npz` with tags uC0 and v1C for the open shells | prefer the cleaned programs in [wide/search/](wide/search/certificates.py) |

## Start from a full checkout

The tested environment is 64-bit little-endian Linux, Bash, GNU coreutils, CPython 3.12.3, GCC and G++ 13.3 with C++20 and signed 128-bit integers. The [pinned packages](requirements.txt) are NumPy and python-flint. Run from the repository root.

~~~bash
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
bash handoff.sh
~~~

[The handoff check](handoff.sh) validates the checksums, checks the sets at the 37-, 25-, 19- and 13-map stages, verifies the reconstruction plans and small reference examples, reconstructs the open list from the stored numerators, and recompiles the integer verifier for one leaf. It also checks manifest coverage in a Git checkout. Expect 4,537 open regions in the export and an **open** result for the example intersection. The tally and inspection stages omit expensive numerical comparisons.

## What has been proved

| Result | Where to check |
|---|---|
| $1072208558039214/2^{42}\le E_{25}<243.812760299$ for the sum over unordered pairs | [Lower bound on 37 maps](rigorous/README.md) and [feasible candidate](local/README.md) |
| Every minimizing hull triangulation occurs among 13 cyclic words | [Final list](closing/left.txt), [last six exclusions](closing/README.md) and [the 19-map stage](refined/README.md) |
| Joint chord radii .3444 at the candidate and 9050, .32964 at 429 and 6066 imply the candidate orbit under the local hypotheses | [Four-reference proof](arcglobal/README.md) |
| A different minimizer must have normalized squared projection error $1<\rho<7.885$, tightened to $\rho<5.898$ on maps 59 and 60 | [Projection comparison](lens/UNION.md) and [253 additional exclusions](lens/GRAM.md) |
| The remaining search can use 39 measured lengths and eight ordered anchor choices | [Oriented reconstruction](net/README.md) and [filter](lens/filter.py) |

The independent energy ledger uses 4,090 leaves. The projection comparison uses a different partition with 7,333 leaves. It closes 2,543 directly and 253 by the first harmonic. Of the 4,537 open regions 2,575 lie on the six maps excluded since then. Map 59 accounts for 993 of the other 1,962, map 60 for 544 and the other 11 maps for 425. Counts alone give no runtime estimate.

## Reproduce the results

Use a fresh scratch path for each run. The two commands below have different scopes.

**All published reductions, including graph generation**

~~~bash
run=$(mktemp -d)
bash engine/replay.sh "$run/full" 16
~~~

This is the [full driver](engine/replay.sh). The linked analytic arguments are also part of the proof. [The shorter replay](compact/CORE.md) stops at 25 maps and omits the independent energy floor. [The stored-census route](README.md#replay-the-computation) skips graph regeneration. The [Worldstream notes](WORLDSTREAM.md) and [run records](evidence/README.md) describe what was actually executed.

**The last six exclusions, after the 19-map stage**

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

1. Read each line of [the compressed JSON Lines file](lens/open.jsonl.xz) as one region. Keys such as **60_1010100011** give the map ID and the left/right path of its binary splits. Skip the rows of maps 70, 73, 1922, 2047, 2462 and 13201257, which are excluded. Map 60 is catalog 430. Use the actual word and [frame permutation](refined/FRAME.md) to move between label orders.
2. Keep all eight matching choices for a region unless an independent proof removes one. The plan indices are zero-based. The score limit for these eight choices is .976. The separate fourteen-choice proof uses .85. A chosen matching can depend on the configuration.
3. [Group identical measured intervals](lens/UNION.md#applying-the-39-length-filter) to share reconstruction across 36,296 intersections using 24,624 distinct input boxes. Keep the unmeasured cuts, projection weights and map conditions for each row. A failed trial or an open result leaves that intersection outstanding.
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
