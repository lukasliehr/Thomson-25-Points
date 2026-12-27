# Replay evidence

These are transcripts of runs on Worldstream. The proof checkers use the source data in the linked modules. They do not read these transcripts as certificates.

## Complete proof

The [complete run](completeClean.log) checks the fresh census through
the final zero-word remainder in the standalone package. See
[the archive digest and timing](../WORLDSTREAM.md#complete-standalone-replay),
[the proof](../finish/README.md) and [the final ledger](../finish/ledger.csv).

## Earlier research checkpoints

The [research handoff](../HANDOFF.md) describes the replay commands. The earlier energy floor comes from [rigorous/lower.csv](../rigorous/lower.csv). The [intermediate regions](../lens/open.jsonl.xz) come from a separate projection calculation.

| Transcript | What the run checked |
|---|---|
| [Projection replay](current/projection.log.xz) | All 7,333 projection numerators, the auxiliary first-harmonic comparisons, and exact regeneration of the 4,537 open regions from a clean GitHub snapshot. |
| [First harmonic](current/gram.log.xz) | An additional integer replay of the 253 affected leaves and their matrix inequalities. |
| [Energy sample](current/energy-sample.log.xz) | 634 leaves on seven of the 37 maps, including the complete map 1911 tree that determines the lower endpoint. See [the full ledger construction](../WORLDSTREAM.md#global-distance-and-updated-energy-comparisons) for the other leaves. |
| [Charts and local comparisons](current/analytic.log) | Four-anchor and reconstruction checks, the common-label chord corridor and the enlarged local classification. |
| [Chord tests](current/corridors.log) | Both the infinite line in the prescribed labels and the segment under arbitrary labeling. |

The projection replay is conditional on the earlier proofs. The generation of the original census has its own record. File names beginning with 25 or 37 refer to earlier runs, some with superseded bounds.

## Earlier checkpoints

The two sets of generated words were compared after decompression.

* [Fresh census](fresh.log), [part completion log](enumeration.log), [per-part counts and digests](worldstream.json), [scanner build](rebuilt.log) and [checks with and without lookahead](repeatpilot.log).
* [Earlier geometric checks](base.log), [short graph](short.log), [four stopping regions](tube.log), [stationarity correction](forces.log) and [the earlier graph record verification](account.log).
* [Compact result](compact.log), [spline witnesses](consistency.log), [difficult degree-5/6 maps](frontier.log), [combined covers and final energy bracket](enclosure_final.log), [final shape restrictions](shapes.log) and [flat-facet proof](flip_replay.log).
* [Elimination sizes](layout.log), [independent comparison](audit.log) and [joint bound on graph 430](conditional.log).

The original reduction used separate high and mixed line numbers. They do not collide on the 1,038-case list. The [mapping to the old degree-5/6 catalog](../fast/mapping.csv) is indexed by high-branch ID. The [earlier lower-bound ledger](../enclosure/lower.csv) belongs to the 69-map stage. Use [the current 37-map ledger](../rigorous/lower.csv) for the stronger energy floor. The binary scale $b$ denotes a denominator $2^b$.
