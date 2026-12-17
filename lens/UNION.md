# One normalized test for the global comparison

Let $P$ range over the four [reference configurations](../arcglobal/README.md) with the following cutoffs. Let $\pi$ permute their 25 rows. Use the [projection error](README.md#a-linear-inequality-for-distance)
$$
 s_{P,\pi}(X)=\|(I-H_{\pi P})X\|_F^2,\qquad
 \rho(X)=\min_{P,\pi}\frac{s_{P,\pi}(X)}{\tau_P}.
$$
The minimum is over all permutations. It is invariant under relabeling and orthogonal transformations. No choice of an orthogonal alignment is needed to evaluate a projection.

| Reference | Candidate | 9050 | 429 | 6066 |
|---|---:|---:|---:|---:|
| $\tau_P$ | .11355 | .11356 | .10400 | .10449 |

For a global minimizer, $\rho\le1$ implies the candidate orbit by [the local theorem](../arcglobal/ENTRY.md). The new global argument proves **$\rho<7.885$ for every global minimizer**. In particular every global minimizer has a matching to at least one of the four references with joint chord distance below .969. The same matching has the indicated projection bound. The numerator is a squared norm and is generally smaller than the squared joint distance.

| Input maps | Binary regions | Strict upper bound on $\rho$ | Joint distance | Regions still open |
|---|---:|---:|---:|---:|
| [16 maps except 59, 60 and 73](union.xz) | 761 | 7.885 | .969 | 761 |
| [73](hard.xz) | 5,035 | 7.721 | .959 | 2,239 |
| [59 and 60](tighter.xz) | 1,537 | 5.898 | .836 | 1,537 |
| **Total** | **7,333** | **7.885** | **.969** | **4,537** |

The 2,796 closed regions all occur on map 73. In 2,450 the weighted projection has a nonpositive strict upper bound. This contradicts nonnegativity. Another 93 imply entry into the local theorem. A [25 by 25 matrix comparison](GRAM.md) excludes the remaining 253 by retaining the first harmonic square. Region counts depend on the adaptive partition and do not estimate the fraction of configuration space covered or the time to finish. All 19 maps retain open regions.

## Averaging the exclusions

For each word the file supplies just 14 explicit pairs $(P_j,\pi_j)$. They need not approximate all permutations or include a closest one. These assignments specify whole 25-point tuples and are independent of the anchor matching choices. The [checker](union.py) verifies the permutations, the references and the binary subdivisions of the entire edge domain.

On a leaf let $w_j\ge0$ be the supplied integers divided by their positive sum, and write $\bar s=\sum_j w_js_{P_j,\pi_j},\ \bar\tau=\sum_j w_j\tau_{P_j}$. The checker uses the **average of the 14 projectors** to prove $\bar s<q$ with the [integer bound and rounding allowance](README.md). Hence
$$
 \rho(X)\le \min_{j:w_j>0}\frac{s_{P_j,\pi_j}}{\tau_{P_j}}
 \le\frac{\bar s}{\bar\tau}< \frac q{\bar\tau}.
$$
The middle comparison is a weighted mean with weights proportional to $w_j\tau_{P_j}$. At least one of the positive-weight assignments witnesses the upper bound. Apply the [polar comparison](README.md#converting-projection-error-to-joint-chord-distance) to that individual reference. The average matrix need not itself be a projection. The local implications at all four references are simultaneous.

## An inequality retained on each open region

The same certificate gives more information for a proposed minimizer outside the candidate orbit. Write $\epsilon=600(5.1\cdot10^{-10})$. Let $\Phi_l$ denote the unit harmonic features of degree $l$ on the 25 labels, and $Y_l$ the exact 24-column factor at that leaf. Then
$$
 \boxed{\quad
 \sum_{j=1}^{14} w_j(s_{P_j,\pi_j}-\tau_{P_j})+
 \frac{1}{2\beta}\sum_{l=1}^{13}\|Y_l^T\Phi_l\|_F^2
 <q-\bar\tau,\qquad
 q=(U-m/2^{42})/\beta+\epsilon .
 \quad}
$$
This follows by retaining the harmonic squares as in the [inertia argument](../rigorous/INERTIA.md). No unknown orientations are needed in this inequality since the square is $\operatorname{tr}(Y_lY_l^T P_l[XX^T])$, with the Legendre polynomial applied entrywise. Each term is nonnegative on a putative counterexample. In particular one may discard any terms for a weaker rejection test. Additional necessary tests include the [chord inequalities](CORRIDOR.md) and [stationary equations](../anchors/SEARCH.md). Proving that every remaining region contradicts one of the necessary conditions or entails local classification is still open.

## Replay and export

The [compressed export](open.jsonl.xz) contains all 4,537 open regions. The verifier regenerates this list and compares it byte for byte in an all-map replay. Run from the root after the [prerequisites](README.md). Use a new path for the optional output.

~~~sh
python -B lens/union.py --jobs 12 --frontier /tmp/thomson25-frontier.jsonl
~~~

For a partial run, the stage choices standard, hard and tight correspond to the three table rows. The inspection flag reads the stored numerators, skipping the expensive integer calculations. It cannot certify them. The default verifier recomputes them all and checks equality against [bounds.xz](bounds.xz). That file contains signed 64-bit little-endian numerators in table order, with lexicographically sorted leaf keys within each part.

For each remaining region the export contains the map ID, the binary leaf key, the numerator $m$, the positive integer $b=10^5\beta$, the rational upper bound $q/\bar\tau$, the edge restrictions and all positive-weight assignments. A restriction is a triple giving the zero-based lexicographic edge index and two endpoints in thousandths. Other edges use $[580,1175]$ in the same units. The [graph-distance bounds](../joint/README.md) on nonedges continue to apply. Each assignment gives the reference ID, the word of 25 letters and the integer weight before normalization. At word position $i$ use the reference row whose index is the letter, starting with a for zero. Empty space outside the listed regions has already been excluded for a different minimizing orbit.

After decompression each matrix file has a preorder header with the map ID and the 14 assignment lines before its tree. Each leaf holds 9,842 integers, comprising $b$, a tolerance in millionths, 14 nonnegative weights and the 9,826 [spline entries](README.md). The same difference and byte-plane encoding as in the two smaller covers is used.

The [single-leaf driver](leaf.py) recompiles the integer verifier for a named path, compares its numerator to the ledger and checks its classification against the export. [Example commands](../HANDOFF.md#resume-with-one-region) cover both a surviving leaf and a first-harmonic exclusion.

## Applying the 39-length filter

The export also gives a list of eight zero-based plan indices at each region, one per [ordered anchor matching](../net/README.md) in file order. If more than one plan realizes the same matching on a map, [filter.py](filter.py) chooses one minimizing the product of its 39 measured interval lengths after applying the leaf cuts. The initial interval for this comparison is $[580,1175]$ in thousandths. Any compatible construction works because it recovers the 21 retained rows with the same four omitted labels. Ties use the smaller plan index.

The $4,537\cdot8=36,296$ chart intersections give **24,624 distinct input boxes** when equal plans with identical measured cuts are grouped. Use the function **group** to obtain the lists of regions associated with each input box. This only shares the reconstruction work. Keep all unmeasured restrictions, map conditions, reference assignments and numerical bounds of the individual regions.

The function **test** accepts an exported row, a plan index and a dictionary of 39 outward intervals keyed by the measured pairs in the common frame. It first compares the measured cuts. The [anchor inverse](../net/inverse.py) then supplies a joint error and all dot intervals. The remaining comparisons include full reference distance, [hull geometry](../refined/FRAME.md), the other cuts, [the chord corridor](CORRIDOR.md), individual and weighted projection bounds, the energy and force balance. Indeed, writing $t_{ij}=G_{ij}$ and $r_{ij}=\sqrt{2-2t_{ij}}$, stationarity implies
$$
 \sum_{j\ne i} (t_{jk}-t_{ij}t_{ik})/r_{ij}^3=0
$$
for every $i,k$ by taking a scalar product with $x_k$. Excluding zero from even one interval suffices.

The filter is conditional on the verified export and the indicated matching having score at most .976. Every minimizer has such a matching. The return value **open** means no decision. The examples in the script exercise 35 small reference boxes. The projection and energy inequalities have been verified on the stated whole regions, but no subdivision solving all the open boxes has been found.
