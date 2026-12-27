# Final comparisons for the Thomson problem on 25 points

The [ledger](ledger.csv) lists complete triangulation covers after the
[eleven-word reduction](../bridge/README.md). [left.txt](left.txt) gives
the exact remaining words for a putative minimizing orbit different from
the certified candidate. Every result below concerns the sum over unordered pairs.

## Argument

Extend the energy to collisions by positive infinity. By compactness and
the finite [rational comparison](../local/README.md) a minimum exists,
is attained at distinct points and is stationary. Write \(X\) for such
a minimum and \(U=243.8127603\). The exact rational reference \(P_0\)
satisfies \(E(X)\le E(P_0)<243.812760299<U\). The tighter inequality
supplies the cutoff for separation, and the first comparison supplies
the hypothesis for the local theorems. Suppose that \(X\)
does not lie in the orbit of the certified local minimum \(X_*\).

1. Apply the [separation theorem](../marked/README.md), the
   [directional support estimate](../globalplus/SUPPORT.md) and the
   [graph-distance bounds](../joint/README.md). Triangulate every
   nonsimplicial facet by arbitrary diagonals. The exhaustive
   [generation and labeling argument](../engine/README.md) and
   [seven-color and matrix tests](../metricplus/README.md) put its
   cyclic word among 1,038, up to labeling and orientation.
   [Fresh generation](evidence/fresh.log) on Worldstream matched
   all 513 parts, scored 345,352,840 triangulations and reproduced
   all 1,038 words in order after the subsequent comparisons.
2. The [inertia estimate](../metricplus/INERTIA.md) and local
   comparisons in [two coordinates](../softplus/README.md),
   [closest charts](../arcglobal/README.md),
   [eight shells](../bridge/cover/README.md) and
   [both direct intervals](../bridge/weak/OUTER.md) imply that **every**
   matching to **each** reference must fail its projection test.
   For an ordered reference \(P_j\), let
   \[
      s_j=\operatorname{tr}[(I-P_j(P_j^TP_j)^{-1}P_j^T)XX^T].
   \]
   Hence \(s_j>\tau_j\), with \(\tau_j\) the proved cutoff or a
   smaller one. These are simultaneous inequalities. No search for the
   nearest assignment is required to apply any subset of them.
3. Use the [spline comparison](../consistency/README.md), allowing
   [shared-edge angular transfers](../bridge/angfast/README.md) and
   [opposite chords](../bridge/geometry/README.md). On a terminal box
   the directed verifier proves
   \[
      E(X)-\sum_j \beta_j (s_j-\tau_j)\ \ge\ L>U,\qquad \beta_j\ge0.
   \]
   Here \(L=m/2^{42}\) for the combined witnesses and the pure
   energy bounds. For the older projection files the rounded
   projector requires the correction given below.
   This is impossible by steps 1 and 2. Zero weights give a pure energy
   exclusion. At the candidate itself the projection inequalities need
   not hold, so the argument allows the true minimizer.
4. Cover the full product of side ranges on each word. Any subdivision
   may include unrealizable lengths. Every cut keeps its two closed
   children, subject only to the independently verified symmetry
   reduction below. The checker compares the input words and removes
   an ID only after the complete proof for that word passes. This
   argument works equally at flat diagonals, without assuming that
   a single triangulation represents all neighboring hulls.

## Conclusion

The [last ledger](ledger.csv) covers every one of the eleven words.
For a different minimizing orbit there are **zero** remaining words.
In particular the proof covers all realizations of the candidate's
own word 60 under the hypothesis that all projection tests fail.
Even a configuration tying the minimum satisfies the hypotheses
used for \(X\). The contradiction rules out every minimizing orbit
except that of \(X_*\). Since a minimum exists, \(X_*\) attains it.
Thus \(E(X)\ge E(X_*)\) for every configuration, with equality exactly
for its relabelings and orthogonal images.

The [certified value](../local/README.md#theorem) to 80 decimal
places, truncated, is

~~~text
243.81276029876573686843843553107353839662123862890472612656643511514683677063252552
~~~

The proof uses 29,071 and 59,362 terminal regions in the two
comparisons starting from the 1,038 words. This count excludes the
preceding census, local polynomial boxes and lower-dimensional
subdivisions within each numerical inequality. The final set of
88,433 regions is separate from the historical partition in
the projection experiments.

The smallest dyadic numerator in the eleven final covers is
\(m=1072299859956018\) on word 60. The exact check is
\[
10^7m-2438127603\cdot 2^{42}=1559671596288>0 .
\]
This margin applies to the **weighted inequality on the box**. It
does not assert an energy gap from the minimizer to nearby points.
The [binary files](data) for these eleven covers occupy 620,998,038
bytes. These are the individual replays, in search order.

| Word | Terminal regions | Circumradius limit | Replay |
|---:|---:|---:|---|
| 56 | 934 | .584 | [Record](evidence/replay56.log) |
| 2464 | 1,988 | .607 | [Record](evidence/replay2464.log) |
| 1912 | 1,011 | .607 | [Record](evidence/replay1912.log) |
| 2028 | 882 | .607 | [Record](evidence/replay2028.log) |
| 2450 | 1,608 | .607 | [Record](evidence/replay2450.log) |
| 1921 | 1,897 | .607 | [Record](evidence/replay1921.log) |
| 57 | 1,120 | .584 | [Record](evidence/replay57.log) |
| 1320 | 4,358 | .584 | [Record](evidence/replay1320.log) |
| 1911 | 18,180 | .584 | [Record](evidence/replay1911.log) |
| 59 | 8,755 | .584 | [Record](evidence/replay59.log) |
| 60 | 18,629 | .584 | [Record](evidence/replay60.log) |

## A shorter route through the earlier certificates

[earlier.py](earlier.py) reads the 1,038 input words. It consumes one
complete certificate per removed ID and compares the residual words
byte for byte with [the eleven-word list](../bridge/left.txt).
The [one-thread replay](evidence/earlier.log) verified 1,027 maps on
29,071 terminal regions in 343.379 seconds. Its least surplus over
the target was greater than .0000863. The [structural tests](evidence/structural.log)
and [construction of the universal tables](evidence/universal.log)
ran separately on the same host.
There is no need to reprove the weaker energy floor, enumerate the
flat facets separately, solve the inverse problems or build the open
projection partition to check this implication.

* The earlier 16-column matrices are embedded into the 24-column
  representation with eight zero columns per factor. The verifier
  uses the original dyadic numbers, arbitrary precision integer
  comparisons of the final scores and freshly enclosed maxima.
  At a cut on a nonedge, graph distances determine the starting
  interval in the same lexicographic order as the C++ checker.
* For the six projection covers the code checks the full original
  tree and each permutation with [union.load](../lens/union.py).
  This includes the original 66 tree. For a convex average with
  total coefficient \(b/10^5\), the off-diagonal entries of the
  average projector are rounded with error at most \(5.1\,10^{-10}\).
  The cost for all off-diagonal terms is at most \(600\) times
  this error times the total coefficient. The verifier subtracts
  it before comparing with \(U\). With \(\bar\tau\) the corresponding
  weighted average of cutoffs it tests
  \(L=m/2^{42}+(b/10^5)(\bar\tau-600\cdot5.1\cdot10^{-10})\).
* The [directed arithmetic](../bridge/speed/README.md) uses the
  stronger support inequality on every face. The original signed
  integer checks and their ledgers remain available separately.
  Their exact numerical lower bounds can differ from the new ones.

## Whole-map archives

[check.py](check.py) reads the integer minimum numerator and number of
leaves for each word. The fourth column is a circumradius limit in
thousandths. Both .607 and .584 follow from the verified strict upper
bound .5838. The program builds [combined.cpp](../bridge/speed/combined.cpp)
in the corresponding mode. It uses explicit directed rounding,
independent integer sample checks, and the interpolation estimates for
[the combined price](../bridge/speed/COMBINED.md).

Each file in [data](data) represents a whole word. In
[cover.py](cover.py) a header gives the ID, cyclic word, cutoff
dictionary and 14 permuted references. The initial 69 edge intervals
are \([580,1175]\) in thousandths. With the optional short flag, the
checker imposes only the [proved restrictions](../bridge/stress/README.md)
on words 59 and 60. The order of edges is lexicographic in the endpoint
pair, using vertex numbering starting at zero.

An unsigned 32-bit byte count precedes the preorder tree. A zero
byte denotes a terminal box. A byte from 1 to 69 gives the edge index
plus one and is followed by a 16-bit interior cut in thousandths.
Subtract 70 instead for a paired cut. Leaves follow in the determined
order. A block stores the row count, width and compressed length as
three unsigned 32-bit numbers before an XZ stream. Integer fields
are little-endian. The decoder reverses a byte transpose, a signed
integer encoding and differencing of the spline fields. Split files
with consecutive three-digit suffixes are concatenated in that order.

Each row specifies two binary fractional precisions, an error target,
the number of angular inequalities, and their data with the harmonic
factors, splines, weights, diagonal parameters and knots. The checker
restores dyadic integers to the native scales and calls
[input_data](../bridge/angfast/packet.py) on the reconstructed box.
Optional [rank reduction and rounding](trim.py) only produce
proposals. If a rounded proposal fails, the packer can try more
precision. Only the delivered rows enter replay. The verifier checks
strict positivity on each, enforces one row per leaf in traversal
order and rejects missing or trailing data. The queue, optimizer and
search log have no role in the result.

### Three children in place of four

[fold.py](../bridge/angfast/fold.py) checks a permutation of order
two on 59 against all cyclic links. Write \(g\) for its induced
involution on the edge indices. A paired node is allowed only if
every interval equals that on its image and \(g(e)\ne e\). Split
both \(e\) and \(g(e)\) at the same interior value \(t\), writing
0 for the lower interval and 1 for the upper. Keep
\(00,01,11\). A tuple in \(10\) is carried into \(01\) by the
verified permutation, since all other intervals are preserved.
Being a different globally minimizing orbit is invariant under that
permutation. The witness on the image box may use entirely different
assignments. Equality at the cut is included. This argument imposes
no geometric symmetry on a minimizing configuration.

## Reproduction on a proof host

Use the [repository environment](../README.md#replay-the-computation)
and a little-endian x86-64 CPU with AVX-512F. Build without fast math
for every verifier. The following commands run from the project root.

~~~sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
bash finish/direct.sh /tmp/thomson25-new 12
~~~

Use a new scratch directory. The command includes fresh generation.
For independent component replay, after the 11-word theorem and its
prerequisites, use `bash finish/replay.sh 12`. For just the final
tree arithmetic use `python -B finish/check.py --complete --jobs 12`. The
`--map` option in place of `--complete` selects one recorded word and `--inspect` skips
numerical verification. Checking a ledger by itself cannot establish
a new exclusion.
