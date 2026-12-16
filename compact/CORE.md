# Thomson 25, compact mathematical and computational reduction

This archive contains a proof that every minimizing hull triangulation lies in an explicit list of 25 maps, together with a reduction of the continuous problem to **42 real coordinates**. It is a partial computer-assisted proof. The global optimality and uniqueness of the certified local minimum remain open.

## Replay

Run on little-endian 64-bit Linux with GCC and G++ supporting C++20 and signed 128-bit integers. Use a new scratch path. Reference runs used Python 3.12.3, NumPy, python-flint and GCC 13.3. The included generator is plantri 5.8 with the supplied lookahead and scoring routines.

~~~bash
sha256sum --quiet -c SHA256SUMS
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
bash compact/replay.sh /tmp/thomson25-core 12
~~~

The full driver checks the geometric prerequisites, rebuilds the universal tables, regenerates the 513 parts of the spherical map census and checks the graph-specific exclusions. It then verifies the compact moment, spectral, stereographic and conformal comparisons. The proof includes the mathematical arguments in the linked modules. No numerical optimizer is required.

## Reading the result

1. [Structural proof and generation](SMALL.md) take the graph search from 345,352,840 priced triangulations to 11,389 using three tables.
2. [Seven colors and the subsequent checks](metricplus/README.md) reduce these to 1,038. [Labelled splines](consistency/README.md) reduce them to 168. [Five additional covers](frontier/README.md), the [69-map stage](enclosure/README.md) and [32 more exclusions](rigorous/README.md) leave 37.
3. [The remaining cases](remaining/README.md) give the final list, the exact exclusion ledger and the paths and possible hulls obtained by forgetting flat diagonals.
4. The [centroid comparison](metricplus/CENTROID.md), [inertia comparison](metricplus/INERTIA.md) and [spectral gap](spectral/README.md) give graph-independent restrictions. The [42-coordinate reduction](center/OMIT.md) and [domain bound](center/DOMAIN.md) use the [conformal estimate](center/README.md) and the [stereographic tests](chartplus/README.md).

The [local curvature estimate](../stiffness/README.md) bounds the number of local free coordinates by 22 on sufficiently small rotation slices. That estimate and the 42-coordinate global reduction apply to different parameterizations.

The compact route omits the historical proofs it replaces, the separate absolute lower-bound trees, the 47- and 44-coordinate alternatives and various experiments. Their descriptions and links in shared module notes refer to the full project. Run the commands here for this archive. In particular the 42-coordinate proof needs only the boost part of `center/check.py`. It uses no hypothesis that any one of the surviving maps has a unique stationary realization.
