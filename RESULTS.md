# The 69-map checkpoint

The [later reduction](rigorous/README.md) proves a stronger lower bound, and subsequent reductions leave [25 maps](remaining/README.md), then [19 maps](refined/README.md) and now [16 maps](closing/README.md). See the [research handoff](HANDOFF.md) for the current search. This document describes the earlier 69-map stage.

For 25 unit vectors write $E=\sum_{i<j}|x_i-x_j|^{-1}$. Let $E_{25}$ be the minimum. The new computer-assisted reduction gives
$$
\boxed{\frac{34309013520336007}{140737488355328}\le E_{25}
\le E(X_*)<243.812760299.}
$$
In particular $E_{25}>243.78020327969$. The upper configuration $X_*$ is a [certified strict local minimum](local/README.md) with energy beginning $243.81276029876573686843843553107353839662$. It has a reflection plane, 44 triangular facets and one quadrilateral. **A proof that it is the global minimum is still missing.** The gap between the rigorous lower bound and the displayed upper cutoff is less than .032558.

The proof of the bracket is conditional on the correctness of the mathematical reductions and numerical checkers in this package, including the completeness of the bundled plantri generator. It uses no numerical fit as evidence of an exclusion. The [69 words](enclosure/left.txt) are a necessary list. A word can admit multiple critical configurations and the same point set can have multiple words through choices of flat diagonals.

## The new reductions

### 1. Three-connectivity before enumeration

Take **every** triangulation $G$ of the hull and the graph $H$ of all chords strictly shorter than .925. Short chords are genuine exposed edges. Seven small [positive-kernel tests](short/README.md) now give three-connectivity of $H$, including minimum degree three. [At most three vertices](short/THREES.md) have short degree three. These tests are independent of the large census. One useful inequality exploits the integrality of a degree without specifying it. At a vertex of spherical corner angles $\alpha_j$ one has
$$
\sum_j\max\{a(\alpha_j-2\pi/5), b(\alpha_j-2\pi/6)\}\ge0,
\qquad a\ge0\ge b.
$$
For degree at most five use the first term throughout. For degree at least six use the second. The [earlier counts](link/README.md) also give $j\le4$, $m+j\le13$ for any subset of $m$ long edges, where $j$ counts pairs of selected sides within common triangles.

### 2. New graph exclusions

The [earlier proof](PROGRESS.md) ends at 1,038 cases. The new arithmetic uses independent linear splines for two functions at each edge. One transfers a price between the opposite triangles without changing the total. The other prices the sign of the sum of the two opposite signed angles. This allows different behavior at different lengths. In the numerical search the more informative splits often separate two incompatible near-maximizing lengths. The verifier covers both closed subintervals even where its numerical optimizer would have favored one.

| Stage | Remaining |
|---|---:|
| After degree, cycle and prefix tests | 345,352,840 |
| Two universal tables | 41,309 |
| Further color assignments | 11,389 |
| Earlier matrix and adaptive exclusions | 1,038 |
| [870 new whole-domain witnesses](consistency/README.md) | 168 |
| [Five hard degree-5/6 covers](frontier/README.md), 73 leaves | 163 |
| [94 more complete covers](enclosure/README.md), 1,807 leaves | **69** |

All 94 new covers and all 69 remaining cases have machine-readable ledgers. The [exclusion ledger](enclosure/excluded.csv) uses the stricter cutoff 243.8127603. The [lower-bound ledger](enclosure/lower.csv) uses a separate threshold. Sixty-five maps have 703 adaptive leaves and the other four have uniform-grid proofs. All 69 are covered by the lower-bound calculation. Taking the smallest certified rational from the ledger gives the lower endpoint above. It comes from high ID 1531. This says nothing about whether that map is geometrically competitive.

The logical distinction is essential. The global minimizer exists and is stationary and separated. It has energy at most the feasible upper bound. Consequently every allowed triangulation of that minimizer survives the structural implications and cannot be among the strict exclusions. Applying the second ledger to **any** such surviving triangulation proves the global lower bound. Passing the second ledger alone does not remove any of the 69 maps from consideration at the candidate energy.

### 3. Exact shape restrictions

[The check on the remaining words](enclosure/structure.py) gives the following conclusions for every $G$.

* Degrees lie in $\{4,5,6,7\}$. There is **at most one four and at most one seven**. If both occur they are adjacent. Every other neighbor of a four has degree six.
* The diameter is four. From every vertex the sizes of the second, third and fourth distance layers are respectively in $[7,10]$, $[6,9]$ and $[0,4]$.
* For $a=n_4$ and $b=n_7$, $n_5=12-2a+b$ and $n_6=13+a-2b$. The residual counts are exact.

| $a$ | $b$ | $n_5$ | $n_6$ | Maps |
|---:|---:|---:|---:|---:|
| 0 | 0 | 12 | 13 | 23 |
| 0 | 1 | 13 | 11 | 15 |
| 1 | 0 | 10 | 14 | 18 |
| 1 | 1 | 11 | 12 | 13 |

In particular 93 of the original 116 maps having degrees only five and six have now been excluded. The four and seven counts above are restrictions on triangulations. They cannot simply be copied to the unsplit hull, whose degrees may drop when artificial diagonals are removed.

### 4. A geometric use of alternative triangulations

If an added diagonal is flat it can be flipped while leaving the point set unchanged. The new triangulation must also survive. The same necessity holds for a set of designated diagonals under a flip of **any one** of them. The [finite elimination](flips/README.md) removes subsets that fail this consistency requirement. Even before its 11 continuous prohibitions the 69-map test eliminates any pair of flat diagonals sharing a triangle. In particular every facet has at most four vertices. The extra 14 leaves exclude simultaneous families with five quadrilateral faces. Thus the **actual hull has at most four quadrilateral faces**. With $q$ such faces it has $69-q$ edges and $46-2q$ triangles.

There is also a useful combinatorial concentration result. Each of the 69 maps differs after relabeling by at most three diagonal flips from graph 430. Each can be reached by at most two flips from one of three specified templates, with at least 67 of 69 edges shared. The [permutations and paths](flips/nearby.txt) give a fixed finite set of matchings for working with the remaining cells. This is purely a statement about maps. The lengths of common edges may still differ substantially.

### 5. Stronger terminal tests

The [global moment test](tube/MOMENTS.md) gives $|\sum_i x_i|<.03$ and $\|X^TX-(25/3)I\|_F<5/6$ at any potential minimizer. An area expansion and orientation argument convert squared Gram errors on 69 pairs to an aligned displacement bound. Two stages of quartic estimates can concentrate the possible displacement into a cone about the weak mode before applying the final estimate. Six positive matrix checks have order 1,275.

For each of the candidate and the stationary competitors 9050, 429 and 6066 use the indicated reference $P$ and 69-pair set $D$ in [the theorem](tube/README.md). For any labeling put
$$
\Gamma_P(X)=\sum_{ij\in D}(x_i\cdot x_j-p_i\cdot p_j)^2.
$$
At a global minimizer $\Gamma_P\le.010$ implies the candidate orbit for the first center and a contradiction for the other three. This works even if the actual hull has a different graph. The old worst-edge conversion used $.000067$ as a sufficient aggregate threshold. The new test increases that threshold by a factor exceeding 149.

The two centers on 430 differ by less than .0348908 in squared dot-vector distance. Therefore the entire radius-.0357 tube around the segment between them is covered. This includes the middle of the segment where either single-center test would otherwise need careful matching. The [transfer calculation](tube/box.py) also verifies nonempty metric boxes in graphs 8400 and 427 using centers from different graphs.

The [equilibrium correction](forces/README.md) proposed in the earlier report is now implemented and checked. On mixed ID 13002487 it proves $r_{8,18},r_{16,24}>.685$. Without the force terms the same price envelope is provably too low to obtain that exclusion. This example justifies keeping the correction in a branch solver. The measured improvement on entire graphs was small.

## What still prevents a global proof

The hard obstruction is quantitative localization. For example on 430 the [consistent two-state calculation](patterns/README.md) bounds $\Gamma$ by .514316. The new sufficient stopping radius squared is .010. This leaves real work outside the stopping regions. The true orbit and the saddle 9050 have the same triangulation, and their energies differ by only about .00010667546. A map classification cannot resolve the last comparison.

The next proof should try to bound distance to the **union** of terminal regions. For the two 430 centers let $p,q$ denote their dot vectors, $d=q-p$, $v=t-(p+q)/2$. Then
$$
\min(\Gamma_p,\Gamma_q)=\|v\|^2+\|d\|^2/4-|v\cdot d|.
$$
The final term can be priced linearly once the sign is fixed. A tighter search can partition the one scalar $v\cdot d$, bound the transverse squared distance on each interval and use the explicit matchings before introducing more edge variables. The worst cells should be tested on 430 and 429 before extending this to all 69. The proposed scalar partition has not been shown to suffice. No unconditional one-day claim for the still-missing global comparison follows from this work.
