# Worldstream replay

## Complete standalone replay

On 27 December 2026 the [complete transcript](evidence/completeClean.log)
recorded a successful run of the [direct proof](finish/direct.sh) in
a new extraction on Worldstream. The standalone ZIP was 1,238,955,320
bytes. Its SHA-256 digest was

~~~text
74469f2d7d2abb1d542269f0e533f2722df00f0f546a8ae57f30eef16e3eb52c  Thomson25-CAP.zip
~~~

The timed command checked the source manifest, produced the ZIP using
the previously [checked smaller matrix archives](bridge/evidence/packed.log),
extracted it, checked all 558 packaged inputs, inspected the final
partition and ran the driver in the extracted directory with a fresh
scratch path. Both project environment overrides were unset before
replay. The environment retained the installed compiler and Python
packages. All children inherited an idle scheduling policy and a
16-CPU affinity mask. BLAS and OpenMP were limited to one thread per
process. Total elapsed time was **32 min 26.141 s**, with 330 min
39.258 s of user CPU time. The time excludes discovery and the initial
creation of the two smaller matrix archives.

| Verified stage | Result |
|---|---|
| Regenerated census | 513 matching parts, 345,352,840 scored triangulations |
| Universal and subsequent graph filters | All 1,038 input words reproduced in order |
| Entry arguments | Both direct radial intervals closed for all four labels |
| Earlier exclusions | 1,027 words on 29,071 terminal regions |
| Eleven final words | 59,362 terminal regions, no surviving word for a different orbit |

The last line of the complete driver requires an empty remainder.
Intermediate messages about partial results are scoped to their
individual stages. The mathematical arguments in the linked modules,
the completeness of the bundled plantri generator and its splitting,
and the documented arithmetic assumptions are part of the proof.
Reproducibility on this host does not replace independent review.

## Earlier runs

The reference runs on Worldstream used GCC 13.3 and CPython 3.12.3, with NumPy 2.5.5 and python-flint 0.9.0. Use the [replay instructions](README.md) from the repository root in an activated environment. A new scratch directory is required for a fresh enumeration. The host-specific environment, build products, intermediate numerical fits and work logs are separate from the proof files.

## What was rerun through the 69-map checkpoint

The entire 513-part search was repeated on the AMD EPYC 9355P using 24 workers. [The elapsed time was 409.85 seconds](evidence/enumeration.log) and the sum of plantri process times was 9,260.28 seconds. [The regenerated counts and every surviving word](evidence/fresh.log) agreed with the local run. The two machines used different processors, Linux distributions and compiler releases. They share the same generator and pruning logic. Repetition checks reproducibility, while the [coverage argument](engine/README.md) is still essential.

All the required numerical components were checked on Worldstream. The census comparison and the proof from stored census words ran as separate jobs. The word-for-word match and the checked joins connect them. Some discovery work and intermediate runs preceded the switch from the local workstation. The final package uses no assumption about the correctness of a numerical search. The timed commands below were separate, sometimes concurrent jobs on a shared server. These times exclude searches for the witnesses. There was no single end-to-end timed invocation.

| Stage | Elapsed time in the recorded run |
|---|---:|
| [Earlier structural certificates](evidence/base.log) | 8 min 40 s |
| [Build and verification of universal tables](evidence/rebuilt.log) | 7 min 46 s |
| [Full graph generation and pricing](evidence/fresh.log) | 6 min 50 s |
| [Earlier exclusions to 1,038 maps](evidence/account.log) | 13 min 20 s |
| [Short-graph theorem](evidence/short.log) | 3 min 41 s |
| [Four stopping regions](evidence/tube.log) | 2 min 35 s |
| [Equilibrium example](evidence/forces.log) | 7 s |
| [870 whole-map exclusions](evidence/consistency.log) | 1 min 14 s |
| [Five additional degree-5/6 covers](evidence/frontier.log) | 1 min 31 s |
| [94 covers and all 69 remaining lower bounds](evidence/enclosure_final.log) | 3 min 12 s |
| [Flat-facet restrictions and flip paths](evidence/flip_replay.log) | 48 s |

The sum of these times is approximately 50 minutes. Worker counts varied by stage. Some binaries were built more than once. Comparison, optional diagnostics, packaging and numerical discovery are outside this sum. The one-day goal has substantial room for the completed reduction. The unproved global step has no reliable runtime estimate.

## How the difficult cases scaled

On three fixed maps the following counts were observed when raising a common lower threshold. Each entry counts terminal boxes in a successful search. The search settings were allowed to change between thresholds. The first four rows are search diagnostics. Only the last row is needed in the current lower-bound proof.

| Lower threshold | 430 | 429 | 8400 |
|---:|---:|---:|---:|
| 243.760 | 5 | 6 | 3 |
| 243.765 | 18 | 10 | 17 |
| 243.770 | 41 | 28 | 21 |
| 243.775 | 109 | 71 | 43 |
| 243.780 | 218 | 157 | 102 |

Those final three maps already take 477 of the 703 lower-bound leaves. The fitted prices do not currently collapse the remaining gap at the candidate. A proof at the exact minimum will have to stop on a local certificate where equality is possible. Extrapolating the displayed counts to the exact optimum would also ignore this change of stopping criterion.

## Continuation from 69 to 37

The [37-map continuation](rigorous/README.md) was computed on the same Worldstream machine. Its original ledgers contained 4,995 leaves at the exclusion threshold and 4,048 for the earlier energy floor. The current lower-bound files are described below. The [archive audit](evidence/37-audit.log) records the digests, counts and minimum numerators from matching the decoded trees byte for byte with the numerical inputs. The [structural transcript](evidence/37-geometry.log) covers the paths, canonical hulls and complementary diagonal tests.

The strict leaf computations ran in separate jobs. The three hardest lower-bound inputs were replayed in full from their compressed files after tightening 29 tolerances. The [recorded times](evidence/37-largest.log) give roughly 7 to 10 minutes elapsed per map, with four workers for 8400, five for 429 and seven for 430. These jobs ran concurrently on a shared host. All three used the original directed integer verifier from `enclosure/parallel.cpp`. The [extended projection proof](evidence/37-line.log) and [individual displacements](evidence/37-rows.log) were also checked there. The replay driver now skips the superseded .780 lower-bound computation by default. It still checks every earlier exclusion needed for the input set.

The completed work fits within the proposed one-day budget in the measured runs. No runtime for the missing comparison at the candidate energy has been established.

### Clean replay of the continuation

A fresh local clone of the Git bundle at `88533a1` passed `python -B rigorous/check.py --jobs 24` in **11 min 30.986 s** elapsed on Worldstream. The [compressed transcript](evidence/37-clean.log.xz) contains all 9,043 terminal prices. For every path the tolerance and exact lower numerator agreed with the separately checked instance. This timing starts at the 69-map input and covers the 32 further exclusions, the 37 lower-bound trees and the new inertia test. The census, incidence arguments, local comparisons and additional pointwise bounds have separate checks.

The [uniform chart supplement](focus/GAUGE.md) uses 1,107 leaves for the other 875 map and vertex pairs. It took [29.362 seconds elapsed](evidence/37-individual.log) on 24 workers. The prior 50 row comparisons are reused. The two stages together put all 37 maps in the same optimal rotation gauge.

## The 25-map compact replay

From an extracted compact archive on Worldstream, `compact/continuation.sh` passed in **13 min 39.660 s** elapsed with 28 requested workers. Input was the stored census reduced to 11,389 words using the previously verified color labels, with the input digest checked. The [compressed transcript](evidence/25-continuation.log.xz) covers the seven-color filter, the matrix and adaptive joins to 1,038, all subsequent exclusions, the unsplit hull check and the 42-coordinate reductions through the four example boxes. All 11,894 tolerance and numerator records of the 94, 32 and 12 tree batches matched the independent per-batch runs exactly. The individual 1,038-row and analytic proofs have also been run separately.

The timed run did not regenerate the 345,352,840-map census or compute the independent absolute lower-bound trees. It preceded the addition of the Euclidean shape neighborhoods and local stiff-subspace checks. The [final archive check](evidence/25-core.log) verifies the archive hashes, the set joins and the entire analytic supplement including those additional tests. Its tally portion omits numerical tree bounds. The earlier generation evidence is unchanged. The smaller proof remains a reduction of the search, with no established time bound for the outstanding global comparison.

| Graph exclusion data | Previous bytes | Current bytes |
|---|---:|---:|
| 11,389 to 1,038 | 43,893,304 | 6,238,920 |
| 1,038 to 168 | 15,111,372 | 5,925,372 |
| 168 to 163 | 1,106,616 | 1,106,616 |
| 163 to 69 | 23,284,608 | 7,937,456 |
| 69 to 37 | 59,453,276 | 21,644,924 |
| 37 to 25 | — | 22,663,776 |
| **Total from 11,389** | **142,849,176** | **65,517,064** |

The earlier total ends at 37. The current total includes the extra 12 complete exclusions. These sizes count graph-specific proof payloads and the seven-color table. They exclude the common upstream inputs, source, ledgers and the independent lower-bound and localization data. The compact ZIP also includes the upstream code, the bundled generator, proof text and replay scripts.

Historical 37-map logs refer to the pre-compression matrices at `88533a1`. The 870, 94 and 32 exclusion groups now use smaller matrices with newly checked prices. Their graph sets and tree shapes were preserved. The absolute energy lower-bound inputs are unchanged.

## The 19-map reduction and four-anchor proof

The new results start at the verified 25-map checkpoint. The six [complete exclusions](refined/excluded.csv) were checked on Worldstream with the full integer leaf test. The tests used 8 to 16 workers per tree, sometimes concurrently. Each finished binary tree was matched byte for byte to the decoded compressed input, its cyclic word to the previous list and all leaf paths, tolerances and integer minima to the ledger. The original code had an implementation limit of 40 levels. The new reader accepts up to 80, including the depth-41 tree on word 55.

An initial 1,858-leaf trial for mixed ID 13002488 failed on one leaf by about .000043. The successful tree uses finer coefficient rounding and a tighter interval tolerance on that leaf. Its **entire** corrected tree passed in a new 16-worker run lasting 12 min 53 s, including all 1,858 comparisons. The failed tree contributes nothing to the proof. In all, the six complete trees use 6,448 leaves and 26,835,796 bytes after compression.

Starting with those 19 maps, a separate check used the first eight of the [conditional covers](refined/flat.txt) by discovery order to bound the number and arrangement of nonsimplicial faces. This replay used ten workers and took 11 min 34 s on the shared machine. These exclusions apply only on the indicated flat configurations.

The compact route keeps the 25-map checkpoint and prices the three possible four-quadrilateral hulls there directly. Those 572 leaves take 2,460,580 bytes. A test from a clean extracted compact archive passed the file checks, joins from the stored earlier results, the analytic stages and this flat-hull comparison in **6 min 49.710 s** elapsed, with four workers for the analytic checks and eight for the hulls. That run used an earlier valid list of matchings. The smaller lists of 32 and 14 choices were verified separately. The [support calculation](globalplus/SUPPORT.md) now implies the cofacial bound used in the original census. This shortens the mathematical prerequisites. The historical marked-edge proof remains available in the full research replay.

The stored census, its previous complete generation, and the unchanged graph comparisons up through the 25-map stage were reused. The above measurements concern additional tests. They do not measure a fresh end-to-end rerun of the repository, the time to find the witnesses, or the cost of the missing global classification.

The ninth conditional cover concerns word 1911 with the two inserted diagonals 17–23 and 21–24. For this cover the final verification was assembled from two integer runs. In the 1,940-leaf run one leaf at path `000010101010011` fell below the cutoff. The other 1,939 comparisons passed. Tightening rounding alone still left a shortfall of less than .000005. A refit of that leaf passed with numerator 1072310248572549 at scale $2^{42}$. The final tree was checked for identical header and splits, identical bytes and tolerances at all unchanged leaves, and the separately verified replacement at that single path. The resulting minimum numerator is 1072300319589778. The 1,940-leaf test took 10 min 56 s on 24 requested workers. The replacement test took about 6 s. The distributed [replay](refined/replay.sh) checks the corrected tree in full and does not rely on the discovery logs.

The latest [14-choice comparison](refined/choices.txt) passed on all 19 maps. The 25-map comparison using 32 choices also passed. All [56 local examples](refined/LOCAL.md) pass both the four-anchor reconstruction and the separate partial alignment tests. One larger partial test uses reversed edges as described there.

## Global distance and updated energy comparisons

All mathematical computations in this update ran on Worldstream. The earlier graph generation and the 19-map theorem were reused. The [lower-bound update](rigorous/README.md) starts from the original 37-map trees. For the 2,693 retained leaves the archived integer inputs were checked against the earlier verified files. The 1,397 new leaves were evaluated with the directed spline proof. The digest of each numerical input was compared with the complete word, intervals, tolerance and quantized coefficients at its place in the assembled trees. All compressed trees were decoded and checked. The inertia test passed on all 4,064 leaves below the upper cutoff. An additional public tree replay on seven maps, including the entire tree of map 1911 setting the floor, verified 634 leaves in 2 min 53.450 s elapsed with 14 workers. Its minimum numerator was 1072208558039214 at scale $2^{42}$.

The [closest-chart proof](arcglobal/README.md) passed with four workers, including 11,416 Bernstein leaves, 116 matrix checks of order 1,175 and 2,610 planar leaves. One run took about 133 s. The [39-length proof](net/README.md) includes all 152 map and matching pairs and verifies 32 partial matching covers with 293,362 rectangle visits. Both [corridor comparisons](lens/CORRIDOR.md) were replayed in full, including the enumeration for arbitrary labeling.

For the [projection comparisons](lens/README.md), the 142-region test took 1 min 46.702 s with eight workers. The 1,779-region cover was checked in three groups. The [normalized comparison](lens/UNION.md) was assembled from integer runs. The 761 leaves on 16 maps are byte-identical verifier inputs from an earlier 810-leaf run that included two more maps. For maps 73, 59 and 60, the hashes of all 6,572 reconstructed verifier inputs were matched to the numerical comparisons as the final compressed files were checked. The [published checker](lens/union.py) recomputes all 7,333 numerators and checks them against the included binary ledger. An additional replay of 51 selected leaves from these three groups and one leaf per map from each of the other two covers agreed with the original results. The 253 [first-harmonic comparisons](lens/GRAM.md) were additionally run together with a fresh replay of all 253 associated integer bounds in 1 min 54.610 s with 12 workers.

These timings concern particular computations on a shared machine. The new proofs were checked in stages. There was no new full regeneration of the census or single timed run of the entire project. No time bound is known for settling the outstanding regions.

## Clean GitHub snapshot replay

On 17 December 2026 a fresh download of [the proof snapshot](https://github.com/lukasliehr/Thomson-25-Points/commit/d9297c487d53f0e8e5537fca17c7fa939ab90732) passed its 701 file digests. The complete [projection calculation](lens/UNION.md) was then replayed from these source files on Worldstream with 40 workers using the following command and an empty output path.

~~~bash
python -Bu lens/union.py --jobs 40 --frontier ../baseline.jsonl
~~~

[The transcript](evidence/current/projection.log.xz) records 7 min 10.465 s elapsed, 244 min 37.145 s user CPU and 30.493 s system CPU. All 7,333 integer numerators matched. After the first-harmonic comparisons 2,796 regions were closed and 4,537 were open. The 36,296 region and matching combinations used 24,624 distinct reconstruction boxes. The regenerated JSON Lines file matched the decompressed [published file](lens/open.jsonl.xz) byte for byte. Its uncompressed SHA-256 digest is **084211a744aa50755f4594a33484b9c3c84f1450ad24c834f5137003fb0b436f**.

This time covers the projection stage including the first-harmonic tests. The earlier graph generation, independent energy floor, proof of the local implications and remaining continuous search are outside this timing.
