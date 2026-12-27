# Map 66 excluded by energy

**Every one of the 1,454 regions of map 66 gives a strict energy contradiction.** The [stored cover](../../wide/local66.xz) supplies the full subdivision, all 14 assignments, and 1,425 unchanged leaves. [The overlay](changes.xz) replaces the other 29 leaves. Of these, 21 previously missed the proved cutoffs from [the local theorem](../../arcglobal/ENTRY.md), and eight entered a proved ball. The larger neighborhoods in [wide](../../wide/README.md) play no role.

## Inequality

Use the [19-map reduction](../../refined/README.md), the [pair bounds](../../joint/README.md) and support assumptions of the [spline comparison](../../consistency/README.md). A minimizing configuration has unordered energy below \(U=243.8127603\) by the [feasible upper bound](../../local/README.md).

On one leaf let \(H\) be the [weighted mean of the reference projectors](../../lens/UNION.md), \(\beta=b/10^5\), and \(t_{ij}=x_i\cdot x_j\). Since \(0\preceq H\preceq I\), \(\operatorname{tr} H=3\) and the rows of \(X\) have unit length,

\[
22-2\sum_{i<j} H_{ij}t_{ij}
=\operatorname{tr}(X^T(I-H)X)\ge 0.
\]

The [integer verifier](../../lens/price.cpp) gives
\(E-\beta(22-2\sum_{i<j}\widehat H_{ij}t_{ij})\ge m/2^{42}\).
[Projection rounding](../../lens/README.md) costs at most \(\epsilon=600(5.1\cdot 10^{-10})\) inside the parentheses, so it suffices to check

\[
E-U\ \ge\ \frac{m}{2^{42}}-U-\frac b{10^5}\epsilon\ >\ 0.
\]

The [ledger](bounds.xz) passes this rational comparison at every leaf. This uses only nonnegativity of the projection error. Neither a classification of stationary orbits nor an enlarged local radius is required. Together with [the previous six exclusions](../../closing/README.md), this removes map 66 from the list of 13 and leaves 12 possibilities.

## Replay

From the project root on the verification host with the [standard dependencies](../../requirements.txt), run

~~~sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python -B bridge/map66/check.py --jobs 12
~~~

[The driver](check.py) reconstructs the revised cover, checks the word and complete binary subdivision via [the original loader](../../lens/union.py), runs the original integer verifier and compares each numerator to the ledger. The overlay uses the 9,842-integer format of the cover. Each header line contains a zero-based leaf index, its binary key and the superseded numerator. Add the corresponding decoded difference row to the old parameter row. The ledger contains signed little-endian 64-bit numerators in lexicographic key order.

* `--original` additionally checks the 29 superseded rows and prints the 21 exceptions.
* `--changes` replays only the replacements. `--inspect` reads the ledger without integer replay. Both are partial checks.
* `--write` generates the ledger by a full run. `--emit FILE` writes the complete revised cover to a new file.

## Discovery

The tolerance in the original verifier accounts for roughly \(46+231/150\) times its value in the final bound. Reducing it on the 21 exceptions put 18 inside the established cutoffs without new factors. Short fits of the remaining three already gave strict energy bounds. To dispense with all local classification, we then targeted strict positivity on all 29 leaves, starting each fit with its own stored factors. Setting the reference constants to 22 in [the search](../../closing/search/search.py) requests an energy bound directly. The search is only a way to propose integer witnesses.
