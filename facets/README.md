# Length restrictions on four quadrilateral facets

Assume a global minimizer has four quadrilateral facets. Count both diagonals in each of the four facets and order the eight Euclidean chord lengths from largest to smallest, \(d_1\ge\cdots\ge d_8\). The calculation proves

\[
 \boxed{d_1<1.110,\qquad d_3<1.080,\qquad
        d_5<1.070,\qquad d_7<1.060.}
\]

All eight lengths exceed \(0.925\) by [exposure of short segments](../marked/README.md). These are **conditional** restrictions. The calculation does not rule out four quadrilateral facets.

## Replay

Run the following from the project directory on a little-endian host with Python and GCC supporting C++20 and signed 128-bit arithmetic. The replay uses the [69-map list](../enclosure/left.txt), [earlier flip argument](../flips/README.md) and their prerequisites. It does not need any later map exclusions or numerical fitting software.

    python -B facets/verify.py --jobs 3

[verified.log](verified.log) records the full replay. The compressed [witnesses](diagonals.xz) take 1,963,440 bytes.

If a later stage proves that only a subset of the 69 words is needed, it is possible to reduce the working data. Use a file with the same IDs and identical cyclic words for that subset. For example, with the smaller list in remaining.txt,

    python -B facets/trim.py --maps remaining.txt --output reduced.xz
    python -B facets/verify.py --maps remaining.txt --payload reduced.xz --jobs 3

An equally valid option is to use the second command without the payload argument. It automatically skips unneeded records in the full bundle. The checker verifies inclusion in the 69-word list. The proof that a smaller list still covers every minimizer must come from the earlier stages.

## Two complementary triangulations

Write \(G\) for any triangulation of the hull and \(S\) for the four chosen diagonals. The [facet classification](../flips/README.md) gives disjoint pairs of triangles, one pair for each diagonal. Different quadrilaterals may meet along a boundary edge or at a vertex. The proof uses no general-position assumption.

For a marked state \((G,S)\), flip all four diagonals. This constructs a second triangulation \(G'\) and a set \(S'\) of the four new diagonals on the same labels. Together the two sets cover all eight chords. It suffices to check these four exclusion tests separately for each triangulation.

| Number of its four selected diagonals | At least this long | Minimum certified numerator on the 118 tests |
|---:|---:|---:|
| All four | 1.060 | 1072343273082407 |
| At least three | 1.070 | 1072344665697939 |
| At least two | 1.080 | 1072320102560716 |
| At least one | 1.110 | 1072309461833654 |

Each numerator divided by \(2^{42}\) strictly exceeds \(243.8127603\), contradicting the feasible upper bound. If \(d_{2j-1}\) reaches the corresponding threshold in the boxed statement, then at least \(2j-1\) diagonals reach it, hence at least \(j\) in one of \(S,S'\). This is one of the excluded events.

## Numerical inequality

The [integer verifier](certify.cpp) uses the [matrix-valued Legendre bound and linear splines](../consistency/README.md) with the [flat-diagonal rule](../flips/README.md#eleven-continuous-prohibitions). The matrix squares, signed transfers between faces, and angular closure terms are unchanged. A selected diagonal has opposite signed angles summing to zero because the four vertices are concyclic. Therefore the multiplier on it need not be nonnegative. Every nonselected edge retains the usual nonnegative pressure.

For each triangulation, the verifier bounds each ordinary edge in \([0.580,1.175]\), each of the eight diagonals in \([0.925,1.175]\), and the other nonedges by the graph-distance lower bounds \(0.925,1.200,1.500,1.750\) at distances two through five, with upper bound 2. Lower bounds on nonedges are [proved earlier](../joint/README.md). In particular all these restrictions apply to the complementary triangulation on the same points.

First accumulate the matrix and angle constants and subtract the nonedge and ordinary triangle prices. There remain eight triangles, each incident to exactly one chosen diagonal. Split each chosen chord at \(1.060,1.070,1.080,1.110\). Keep a five-entry list of upper bounds for the sum of its two triangle prices. **Both triangles must use the same subinterval.** Every entry uses the original directed interval face verifier with the restricted chord range. The tolerance on nonedges is the face tolerance divided by 150 with integer truncation in the common fixed-point units.

The verifier examines \(5^4=625\) assignments of one subinterval to each chosen chord. It subtracts the corresponding four entries and keeps the weakest lower bound for each of the four contrary events. The intervals overlap at their endpoints. When a chord equals a breakpoint, assign it to the interval on the right, which is tested for the event with that threshold. The comparisons of final lower bounds with the cutoff use Python integers.

## Finite coverage and data format

[verify.py](verify.py) reconstructs the [flip elimination](../flips/check.py) from the supplied map list. From the 69 words there are 1,124 possible four-diagonal states before applying the new prices. This initial computation omits the separate five-diagonal prohibitions from the previous stage. Any printed counts for larger sets at this stage thus refer to an overcover.

For 59 of the four-diagonal states, the price witnesses exclude any violation of the displayed inequalities. The verifier checks the first word literally against the input, constructs its complementary word by flips in increasing endpoint order, and checks both that word and all four replacement diagonals. The complementary word itself need not have the canonical labeling of a listed map. It is an actual triangulation of the same hypothetical hull.

Repeat flip elimination with the 59 starting states forbidden. If a counterexample existed, its eight lengths would be unchanged by any flip or relabeling. Every triangulation of that counterexample must therefore belong to the initial family and avoid all forbidden states. This remains true inductively after every deletion round. The resulting four-diagonal set is empty. Smaller diagonal sets only provide necessary conditions for reaching the four-diagonal stage. No property of the optimizer or of its grouping of states enters the proof.

After LZMA decompression the first line is an even number of records. Each consecutive pair is one state and its complement. An ASCII header contains the original ID, the tolerance in millionths, the word and four zero-based edge indices in sorted endpoint order. The newline is followed by 7,226 little-endian signed 32-bit integers in units of \(2^{-26}\), in the order of the [earlier matrix checker](../consistency/proof.h). The exact record structure, the flip operations, and strict inequalities are all verified before a state can be discarded.
