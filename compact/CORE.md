# Thomson 25, compact mathematical and computational reduction

This archive contains a proof that every minimizing hull triangulation lies in an explicit list of 25 maps, with at most **three quadrilateral facets**, together with a reduction of the continuous problem to **39 real coordinates**. It is a partial computer-assisted proof. The global optimality and uniqueness of the certified local minimum remain open.

## Replay

Run on little-endian 64-bit Linux with GCC and G++ supporting C++20 and signed 128-bit integers. Use a new scratch path. Reference runs used Python 3.12.3, NumPy, python-flint and GCC 13.3. The included generator is plantri 5.8 with the supplied lookahead and scoring routines.

~~~bash
sha256sum --quiet -c SHA256SUMS
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
bash compact/replay.sh /tmp/thomson25-core 12
~~~

The full driver checks the geometric prerequisites, rebuilds the universal tables, regenerates the 513 parts of the spherical map census and checks the graph-specific exclusions. It then verifies the moment, support, spectral, local, anchor and partial-matching comparisons and the three conditional flat exclusions. The proof includes the mathematical arguments in the linked modules. No numerical optimizer is required.

## Reading the result

1. [Structural proof and generation](SMALL.md) take the graph search from 345,352,840 priced triangulations to 11,389 using three tables.
2. [Seven colors and the subsequent checks](metricplus/README.md) reduce these to 1,038. [Labelled splines](consistency/README.md) reduce them to 168. [Five additional covers](frontier/README.md), the [69-map stage](enclosure/README.md) and [32 more exclusions](rigorous/README.md) leave 37.
3. [The remaining cases](remaining/README.md) give the final list, the exact exclusion ledger and the paths and possible hulls obtained by forgetting flat diagonals.
4. [Support above .812](globalplus/SUPPORT.md) and the [pointwise estimates](globalplus/RADIAL.md) use stationarity. They join [centroid](metricplus/CENTROID.md), [inertia](metricplus/INERTIA.md) and [the spectral gap](spectral/README.md) as restrictions independent of the graph list.
5. [Recovering four charges](anchors/README.md) gives **39 real variables** modulo rotations and a [shared list of 32 choices](anchors/choices.txt). [The contraction](anchors/SOLVER.md) works on four solid balls and supplies a posterior error test. [Three conditional covers](refined/QUADS.md) exclude the four-quadrilateral case.
6. [A weighted Hessian trace](globalplus/SPREAD.md) gives at least 31 positive tangent directions. [Propagation on rotation slices](stiffness/SLICE.md) gives at most **16 local variables** on sufficiently small balls. This is separate from the 39-coordinate global reduction.
7. [The local orbit comparisons](softplus/README.md), [closest-chart proof](arcglobal/README.md) and [partial matching theorem](completion/README.md) provide termination tests. The verified joint chord radii are .3444 at the candidate and 9050, and .32964 at 429 and 6066. For example, matching 17 specified labels near the candidate within total chord distance .0400 forces the full candidate orbit. The argument imposes no starting conditions on the other eight points.

[A common frame](refined/FRAME.md) places all 25 maps on 61 shared edges with just eight possible diagonal changes. Each word needs at most three of those changes. The full project includes a further reduction of the list of maps, an independent energy lower bound, alternative charts and other experiments. Some links in shared module notes refer to those additional files. This archive focuses on the smaller proof above. The continuous search outside the certified regions remains open.
