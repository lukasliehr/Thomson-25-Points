# Worldstream verification records

These are separate runs of the new reduction on Worldstream on 26–27 December 2026. They use the previous projection ledger and graph results as prerequisites. The original graph census and every earlier energy tree were not recomputed in these runs. The numerical environment used GCC 13.3, CPython 3.12.3, NumPy 2.5.5 and python-flint 0.9.0. BLAS and OpenMP were set to one thread per process.

| Record | Check |
|---|---|
| [Map 66](map66.log) | Full revised cover and original values on the 29 changed leaves, eight workers |
| [Remainders](remainders.log) | All 2,400 original pair bounds plus seven alternatives, ten workers |
| [Six shells](inner.log) | Unchanged matrix and cover checks, three workers |
| [Two outer shells](outer.log) | Reduced matrix list, derived polynomials, complete folded covers, three workers |
| [Archive comparison](packed.log) and [reduced replay](frompack.log) | Exact decoded source comparison and both outer shells using the smaller files, six workers for the replay |
| [Degree-four map](fours.log) | Fit and complete integer replay of all 1,280 regions on twelve workers. [Ledger analysis](ledger.log) uses those numerators |
| [Angular closure](stress.log) | Directed comparisons for two edge slabs and the map 59 automorphism |
| [Diagonals](geometry.log) | Both entry boxes and the fixed-witness controls |
| [Retained charts](../rank/replay.txt) | 1,962 original leaves including the five on 66, all eight choices and inner regions |
| [Five omitted charges](../ell/replay.txt) | Separate 37-variable recovery and spatial sign tests |
| [Combined branch](batchparallel.log) | Verification of a conditional 156-leaf subtree in the original map-56 search |
| [Direct quartic shells](smallreplay_final.log) | All 139 matrices, weak-coordinate covers and published polar thresholds. The [three-worker run](smallreplay.log) preceded the explicit comparison with the threshold table |
| [Hull and region counts](eleven.log) | Canonical hulls, candidate and 1911 frames, four polar cutoffs, new normalized limits and chart grouping. The [12-map checkpoint](latest.log) precedes the last exclusion |

Each of the three shell checks run with `--part` identifies itself as partial. Their union, together with the four scalar entry checks, is the full eight-shell comparison. A zero open count refers to that chart shell only. The mathematical arguments in the linked modules remain part of the proof.
