# A certificate for every completion of a patch

Run `python patches/check.py` after the global geometric lemmas. Each JSON specifies some vertices and their **complete** cyclic neighbour lists in an oriented triangulation. A copy requires an injection on every displayed label and either the listed orientation or simultaneous reversal. Other incidences are free. The argument works in either orientation, since the face labels are used to make transfer signs cancel and the angle estimates do not require a fixed spatial orientation.

The following are lower bounds under the patch hypotheses, rounded down from the verified interval. The degree words specify the degrees of the neighbours of a central vertex in cyclic order. Their length is the degree of the central vertex. A word can be rotated or reversed.

| Patch | Closed stars | Lower bound |
|---|---:|---:|
| 5555 | 5 | 244.13198 |
| 55666666 | 9 | 243.81895 |
| 56666666 | 9 | 243.83982 |
| 56766566 | 9 | 243.83422 |
| 15479, first 12 stars in the selected order | 12 | 243.82704 |
| 9156, first 12 stars in the selected order | 12 | 243.82290 |

The first result is redundant after the four-cycle calculation. It illustrates how a calculation on nine labels accounts for all 25 points. The other three degree words give the precise patches in `structure.wheel` by the [two-ring lemma](../census/README.md). All rim degrees in these four words are at least five. The consecutive outer common neighbours are therefore distinct and none of the additional outer labels can coincide. The two last rows use the explicit stars in the JSON, originally found in [the 731 shard](../census/README.md). The check is valid independently of how those stars were discovered.

## Why the test is valid

Use the [labelled harmonic and face inequality](../graphs/README.md). Let $\mathcal F$ consist of the distinct faces incident with a closed star and $m_e$ count their incidences on edge $e$. In that formula replace $g_e/2$ by $g_e/m_e$ on each of these faces. Every displayed edge still contributes exactly once. Allow vertex multipliers only at closed vertices. Require both the opposite-angle coefficients and the cancelling transfers to vanish for $m_e=1$. The conditions in the complete-graph proof now hold for the partial list.

Every other pair is charged by its own one-variable bound. Start from the complete graph of potential adjacencies. Remove all pairs ruled out by the closed rows and all diagonals of their links. If an edge has both triangles known, any third common neighbour would give a separating triangle. Thus a known adjacency to one endpoint rules out the other adjacency for every additional vertex. Each removal is justified by four-connectivity. Shortest path distance in the remaining supergraph is at most the true graph distance. Use the [graph distance bound](../graphs/README.md#a-constraint-from-graph-distance) with distance capped at four, or just .581 when adjacency remains possible. All unknown positions and all possible completions are covered. No conditions inferred by the search optimizer are used.

## Numerical experiment

The [prefix file](prefix.csv) records a pilot with four triangulations from the 731 shard. For each, the program closes 4, 6, 8, 10 and 12 stars using the explicit ordering in `prefix.py`. The table records the number of labels seen, known faces and sampled margins. Only the two stored prefixes are verified. Most of the early margins are negative, so a fast universal early pruning algorithm remains important.

For the discovery calculations, run from a scratch directory with the search environment and `root` set to the project directory.

```sh
python "$root/patches/wheels.py" 55666666 56666666 56766566
python "$root/patches/prefix.py" sh731.txt 17924 15479 9156 27846
```

These programs save proposals. An individual certificate can be tested by passing its path to the checker. The field `eps` in the checked files gives an Arb upper-bound tolerance that is included once per displayed face. Larger tolerances can lose enough precision to prevent an exclusion.
