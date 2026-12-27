# The Thomson problem for 25 points

This repository gives a **computer-assisted proof of global optimality and uniqueness** for 25 equal charges on the unit sphere. The minimizing configuration has a single mirror plane. Five points lie in that plane and the other twenty form ten reflected pairs.

[Analytic arguments (PDF)](AnalyticArguments/analytic_arguments.pdf) · [Certificate guide](Certificates/README.md) · [Complete replay log](Certificates/Records/completeClean.log) · [Standalone proof](https://github.com/lukasliehr/Thomson-25-Points/releases/tag/v1.0.0)

![The hull of the 25-point minimizer rotating on the unit sphere. The unique quadrilateral is gold and the five points in the mirror plane are green.](Visualization/thomson-25-minimizer.svg)

## The theorem

For a configuration $X=(x_0,\ldots,x_{24})$ of distinct points on $S^2\subset\mathbb R^3$, let

~~~math
E(X)=\sum_{0\le i<j\le24}\frac{1}{\lVert x_i-x_j\rVert}.
~~~

The distances are Euclidean chords. Each of the 300 unordered pairs contributes once.

**Theorem.** There is a configuration $X_*$ such that $E(X)\ge E(X_*)$ for every $X$. Equality holds exactly when $X$ is obtained from $X_*$ by an orthogonal transformation and a permutation of the points.

The first 80 decimal places of $E(X_*)$, truncated, are

~~~text
243.81276029876573686843843553107353839662123862890472612656643511514683677063252552
~~~

* **Location.** The [rational center](Certificates/Reference/center.txt) specifies $X_*$ to within $10^{-50}$ in the joint Euclidean norm after alignment. The [Cartesian coordinates](Certificates/Reference/points.txt) are convenient for plotting or numerical work.
* **Symmetry.** The only nonidentity symmetry is reflection in $z=0$ in the coordinates of the proof. It fixes vertices 2, 8, 13, 15 and 23.
* **Hull.** There are 68 edges, 44 triangles and one quadrilateral. Fourteen vertices have degree five and eleven have degree six. The [facet list](Certificates/Reference/faces.txt) uses labels starting at zero. The quadrilateral has cyclic order $(0,21,11,22)$.

## How the proof works

A minimizer exists by compactness. Strict convexity on a slice transverse to rotations identifies the candidate in a small neighborhood. To prove uniqueness globally, suppose that a different minimizing orbit exists.

1. **Restrict the geometry.** Equilibrium and a feasible upper bound give separation, support and graph-distance estimates. Triangulate each facet, including any flat quadrilateral. Every possible minimizer gives a word recording the cyclic neighbor lists.
2. **Enumerate the words.** The exhaustive generation and the first comparisons reduce 345,352,840 scored triangulations to 1,038 words. A fresh replay checks all 513 parts of the enumeration.
3. **Enlarge the local result.** A comparison around four reference configurations extends the local test to much larger neighborhoods. A different minimizer must miss every one of them under every assignment. This gives simultaneous inequalities in the pairwise inner products.
4. **Cover the continuous cases.** On each box of lengths, harmonic squares, angle sums and shared chords give a lower bound incompatible with those inequalities. The earlier covers exclude 1,027 words on 29,071 terminal regions. The [last eleven covers](Certificates/Final/ledger.csv) verify another 59,362 regions.

The last word, 60, also describes a triangulation of the candidate. The test on that word excludes a *different* minimizer, including one tying the candidate's energy. The [remainder](Certificates/Final/left.txt) is empty.

## Repository

| Folder | Contents |
|---|---|
| [AnalyticArguments](AnalyticArguments/) | The [paper](AnalyticArguments/analytic_arguments.pdf), its [LaTeX source](AnalyticArguments/analytic_arguments.tex) and links from the argument to the individual checks |
| [Certificates](Certificates/) | Numerical inputs grouped by purpose, the Python and C++ verifiers, manifests, entry points and replay records |
| [Visualization](Visualization/) | The rotating hull and the figure showing the two possible diagonals, generated from the coordinate and facet tables |

The [research archive](https://github.com/lukasliehr/Thomson-25-Points/tree/research-archive) preserves the complete working tree at the end of the proof, including the discovery programs, alternative reductions, intermediate results and longer derivations. The [standalone release](https://github.com/lukasliehr/Thomson-25-Points/releases/tag/v1.0.0) preserves the exact ZIP used for the recorded clean replay.

## Verification

The full calculation uses 64-bit little-endian Linux, an x86-64 CPU with AVX-512F, GCC and G++ with C++20 and signed 128-bit integers, Bash, NumPy and python-flint. From this checkout, on a verification host with Python 3.12 and a fresh scratch path, run

~~~bash
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -r Certificates/Verifier/requirements.txt
bash Certificates/replay.sh /tmp/thomson25-replay 12
~~~

To check the files alone, run `python3 Certificates/unpack.py --check` with Python 3.11 or later. This checks hashes and file coverage only. The numerical driver rebuilds the census and requires an empty remainder.

The [clean run on Worldstream](Certificates/Records/completeClean.log) took 32 minutes 26 seconds on at most 16 logical CPUs, including extraction and preliminary checks. The proof relies on the analytic bounds, the completeness and splitting algorithm of the bundled plantri 5.8 generator, and the documented arithmetic assumptions. See the [verification guide](Certificates/README.md) for the trust assumptions and how to inspect a single word.
