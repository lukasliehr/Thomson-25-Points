# Full covers of difficult degree-5/6 graphs

The [closed rows](closed.txt) are high-branch IDs with their exact cyclic neighbor words. Each row has an independent complete binary cover. Under the [marked-pair](../marked/README.md), [support-height](../fan/README.md), [cofacial](../marked/EDGE_BOUND.md) and [graph-distance](../joint/README.md) conditions, these covers exclude the indicated triangulations at the energy cutoff 243.8127603.

The five certificates give the following bounds. The index in the second column comes from the independently checked [relabeling table](../fast/mapping.csv).

| High ID | Degree-5/6 index | Leaves | Smallest certified surplus, rounded down |
|---:|---:|---:|---:|
| 408 | 1673 | 13 | .00121293 |
| 2123 | 9420 | 7 | .00078039 |
| 2126 | 9424 | 34 | .00129048 |
| 2159 | 9492 | 12 | .00129649 |
| 2163 | 9496 | 7 | .00129322 |

Use the full set in [closed.txt](closed.txt) and the independently replayed [trees](trees.xz) for the actual tally. A numerical fit or proposed tree by itself never removes a case.

## Replay

From the project directory run `python -B frontier/check.py --jobs 3` on a little-endian host with a C++20 compiler and signed 128-bit integers. This requires only the standard Python library. The command checks the exact indexed words in the compressed original census batch, verifies the complete tree structures and evaluates every terminal inequality. Workers receive disjoint sets of whole trees. The optional `--check-words-only` switch checks the census matches alone.

The proof uses the [piecewise-linear edge multipliers](../consistency/proof.h) and [directed integer arithmetic](../cells/README.md#directed-arithmetic). Input starts with a decimal count. Each tree starts with its decimal high ID and a newline, followed by nodes in preorder.

* `S e t` splits edge number \(e\) at chord \(t/1000\), with edges in lexicographic order and numbering starting at zero. The first descendant covers the lower half, the second the upper half. Both cover equality at the cut.
* `L k` ends in a newline and is followed immediately by 7,226 little-endian signed 32-bit integers. They are \(13\times25\times16\) factor entries, 25 vertex multipliers and \(69\times29\) edge coefficients, all divided by \(2^{26}\). The tolerance \(k\,10^{-6}\) is rounded down to the integer arithmetic grid. The checker charges its full face and nonedge allowances before the final comparison.

For each tree the [native replay](replay.cpp) starts with edge intervals \([.58,1.175]\) and nonedge intervals \([d_0,2]\), using \(d_0=.925,1.20,1.50,1.75\) at graph distances \(2,3,4,\ge5\), respectively. A split must be interior to the current interval. Both descendant calls must return successfully. At a leaf with lower numerator \(b\), the strict test is

\[
10^7 b > 2438127603\cdot 2^{42}.
\]

Thus every leaf excludes its whole closed box, and induction gives the exclusion at the root. The [recorded output](replay.txt) lists the high ID and path, tolerance in millionths, lower numerator, displayed surplus, number of face visits and elapsed CPU seconds. Path digits 0 and 1 designate the two descendants.

## How the witnesses were found

Only the stored integers and complete covers enter the proof. The search started from numerical degree-13 matrix fits and continued with [the consistency optimizer](../consistency/iterate.cpp). A useful branch heuristic is to find an edge whose adjacent triangles attain their current price maxima at substantially different lengths, and split near the midpoint of the two proposed lengths. Each child may use entirely different Gram factors and multipliers.

For some small margins the largest missed prices were near the circumradius bound. The [sampling routine](domain.h) adds points directly on the surface \(R=.607\). Put \(\alpha_0=\arcsin(.5838/1.214)\) and \(\delta=(\pi-3\alpha_0)/n\). For all nonnegative \(a+b+c=n\) it tests the three chords \(1.214\sin(\alpha_0+\delta j)\), with \(j=a,b,c\). The three ordinary triangle angles then sum to \(\pi\). This helped find improved leaves without changing the continuous verification problem.

[tree.cpp](tree.cpp) proposes the splits and fits. [resume.cpp](resume.cpp) continues a subtree. [prune.py](prune.py) can replace an interior subtree by a single provisional leaf. [refit.cpp](refit.cpp) improves selected leaves using the extra surface samples. [pack.py](pack.py) rounds and serializes the proposed coefficients. A proposed replacement is valid only after the same strict replay. The full trees of 408, 2159 and 2163 were reduced from 19, 18 and 11 numerical leaves to 13, 12 and 7 checked leaves, respectively.


The full replay on the computation host passed all 73 leaves, including both sides of edge 17 at .870 for high ID 2126. See the [verification log](../evidence/frontier.log).
