# From 69 triangulations to 37

The [next stage](../remaining/README.md) reduces this checkpoint to 25 maps. The lower bound below is retained.

**This is a partial global proof.** Write $X=(x_1,\ldots,x_{25})^T$ for the rows of 25 unit vectors and $E_{25}$ for the minimum of $\sum_{i<j}|x_i-x_j|^{-1}$. The results in this directory, together with the [preceding reductions](../RESULTS.md), give
$$
\boxed{243.79200068306 < \frac{1072208558039214}{2^{42}}
\le E_{25} < 243.812760299.}
$$
This leaves a gap smaller than .02076. The upper endpoint uses the [explicit feasible configuration](../local/README.md). Its associated exact stationary configuration is a strict local minimum. Global optimality and uniqueness are open.

The current lower-bound tables replace the original 4,048-region calculation. Of those regions, 2,693 retain the original witnesses and 1,317 use new integer witnesses on the same intervals. Only 38 needed a further partition, giving 80 subregions there. The four replacement files total 46,637,640 bytes, down from 49,183,156 bytes. This uses exactly the same labelled inequalities and public tree verifier. During discovery we improved the lower endpoints by updating the locations of the local maxima on the nonedges and triangles, then optimizing the dual coefficients again. No result from the numerical optimization is a proof input except through the final signed integer arrays.

## Reproduction

From the repository root, after the [69-map checkpoint](../enclosure/README.md), run

```bash
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python -B rigorous/check.py --jobs 12
python -B rigorous/paths.py
python -B rigorous/hulls.py
python -B rigorous/diagonals.py --jobs 4
```

The inertia calculation also uses the polynomial inequality proved by `python -B tube/moments.py`. [The full driver](../advance.sh) includes this prerequisite and the subsequent pointwise and local tests. The partial flag `--tally` on the first command omits numerical verification, including inertia. It cannot certify any bound.

## How to read the proof

A global minimizer exists by compactness, with infinite energy assigned at a collision. Every triangulation of its convex hull must appear in the earlier list. A triangulation of a nonsimplicial facet can be chosen in several ways, so any disproof for one mandatory choice excludes that realization.

* **Exclusions.** The `closed` files contain 32 complete binary trees and 4,995 terminal leaves. Every leaf gives a lower bound strictly greater than 243.8127603. The [ledger](closed.csv) records the minimum numerator and binary scale for each map. A minimizing configuration cannot realize any of those triangulations under the earlier hypotheses.
* **Lower bound.** The `lower` files cover exactly the complement, [these 37 cyclic words](left.txt). Their 4,090 leaves are checked separately at the lower threshold 243.792. The [second ledger](lower.csv) gives the actual verified minima. The smallest numerator comes from high ID 1911, leaf 1911_0000000001010101011. A lower-bound certificate here is compatible with a global minimizer, so this second step does not remove any of the 37 words.
* **Inertia.** The checker retains a degree-two harmonic square at every lower-bound leaf. This gives [the new Frobenius estimate](INERTIA.md) $\|X^TX-(25/3)I\|_F<.425$. It also [sharpens individual point displacements](../focus/README.md) and [extends the infinite-line test](../reach/EXTENSION.md).

The coverage proof reuses [the earlier checker](../enclosure/parallel.cpp), [integer arithmetic](../cells/enclose.h), [harmonic and angular inequality](../consistency/README.md) and [lossless record format](../enclosure/README.md). Each cut at a chord length $k/1000$ includes both closed subintervals. Each leaf holds 7,226 signed integers at scale $2^{26}$. A single leaf can cover a whole graph. Costs are bounded with directed integer arithmetic at scale $2^{42}$. Tolerance is charged in the unfavourable direction. The final comparisons use integer cross multiplication.

[check.py](check.py) reconstructs the preceding set of words and checks exactly which complete trees are present. It forbids duplicates, matches every key and both ledgers, and checks the lower endpoint as a rational. Neither the order of the search nor its logs are proof inputs.

## Concentration of the remaining maps

For any minimizing hull, each triangulation has diameter four, at most one four and at most one seven. Let $a,b$ count the vertices of degrees four and seven. The earlier identities $n_5=12-2a+b$ and $n_6=13+a-2b$ still hold.

| $a$ | $b$ | Maps |
|---:|---:|---:|
| 0 | 0 | 18 |
| 0 | 1 | 8 |
| 1 | 0 | 6 |
| 1 | 1 | 5 |

**Two templates suffice.** Each remaining word can be relabeled to share at least 67 edges and 17 entire neighbor sets with either catalog 430 or catalog 8400. The [finite check](paths.py) recomputes the paths of at most two diagonal flips and checks each relabeling using the cyclic orders. A flip touches only four vertices. The [path ledger](paths.txt) gives the source ID, template ID, permutation from source to template, and the successive edges flipped with intermediate IDs. Letters start at `a` for vertex zero. Intermediate maps need not themselves be possible minimizers. This comparison alone places no bound on the lengths of the shared edges.

| Template | No flips | One flip | Two flips |
|---|---:|---:|---:|
| 430, high ID 60 | 1 | 14 | 7 |
| 8400, high ID 1911 | 1 | 7 | 7 |

Removing the marked flat diagonals and identifying isomorphic unsplit maps gives upper counts 113, 129, 52 and 6 for one through four quadrilaterals respectively. The [proof and simultaneous price test](FLATS.md) restrict the incidences, the eight ordered lengths and two aggregate length statistics when there are four.

## Common coordinate domain

The [new row bounds](../focus/GAUGE.md) give the same 47-dimensional gauge slice around the candidate for every remaining map. In this gauge, all 25 displacements are strictly below .58 and their root mean square is below .275. These bounds hold simultaneously, after one label matching and one orthogonal transformation.

## Continuing the search

The [optional refinement tool](refine.py) starts at one of the checked maps, restores all the current branch restrictions and tries to raise its lower bound. For example, the following produced a seven-leaf comparison above 243.795 for high ID 398 on the development machine.

```bash
python -B rigorous/refine.py 398 243.795 /tmp/398-stronger.xz --jobs 2
```

Choose a fresh output filename. The fitting program uses floating point. Results and running time can vary. A complete tree is saved only after an independent replay with the integer verifier. The optional target must be an integer multiple of $10^{-7}$ at most 243.8127603. The seven-leaf experiment is separate from the common bound.

The three largest lower-bound trees account for 2,995 leaves. At the actual minimum a strict energy exclusion is impossible. A complete proof still has to force every admissible configuration into one of the verified stopping regions, or supply another global comparison that allows equality at the candidate. A viable implementation should use the [interval stopping predicate](../reach/box.py) before splitting a box. Enabling the extended test requires the stated 430 labeling and the [extended proof](../reach/EXTENSION.md). The [joint fan estimate](../dual/README.md) is a further possible improvement. Its sampled gains on other leaves need independent interval checks before they can be used.
