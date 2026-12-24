# What remains in the continuous comparison

For each surviving map, use the [ordered matchings](README.md) of four disjoint directed edges. Given a matching, let $K$ be the 21 retained rows. In the rotation gauge there is a bounded domain in 39 real coordinates. For a global minimizer at least one choice has score less than .85. A minimizer satisfies the stationary equations and $E\le E(P_0)$, where $P_0$ is the exact reference tuple used as a feasible upper bound.

The remaining task is to cover this domain by regions which each prove impossibility or imply the candidate orbit. Equivalently, one can work with a covering in correlated lengths, using the [common template](../refined/FRAME.md) to align possible triangulations. The available certificates do **not** give that covering. The size of a 39-dimensional grid at a small fixed scale grows as the inverse step size to the 39th power.

## The reduced global exclusion

After the [19-map and analytic proofs](../refined/README.md) the [weighted projection comparison](../lens/UNION.md) gives an explicit remaining domain. Of 7,333 regions, 4,537 survive. The [exclusion of six maps](../closing/README.md) removes another 2,575. Each region is a closed box in edge lengths and can contain a continuum of realizations. A point on a split belongs to both children. Any different minimizer must satisfy $1<\rho<7.885$, and on IDs 59 and 60 it satisfies $\rho<5.898$.

For a finite sufficient problem, work through the exported regions. For each one use the [selected oriented construction](../lens/UNION.md#applying-the-39-length-filter) for each of the eight possible matchings. The resulting 36,296 intersections use 24,624 distinct input boxes. Transform the exported cuts from the word to the common frame using [the permutation](../refined/frame.txt). Intersect cuts on measured edges immediately and apply the remaining ones after reconstructing the other lengths. Use the eight matchings with score at most .976 for this formulation. The earlier fourteen matchings with score .85 give a separate option in the original coordinates.

In a putative counterexample every reference assignment in the exported row must violate its local cutoff. At the same time the indicated weighted sum of errors, with the [nonnegative harmonic squares](../lens/UNION.md#an-inequality-retained-on-each-open-region), must be below its certified upper bound. The [chord conditions](../lens/CORRIDOR.md#an-entry-test-with-no-parameter-search) impose additional strict inequalities. Proving infeasibility on these regions suffices. It is unnecessary to find the precise value of the candidate energy or to separate points infinitesimally close to the candidate orbit.

## A verifier for one box

[prune.py](prune.py) combines the trial-independent [contraction](SOLVER.md) with one-sided tests. Its hypotheses include one specified matching, upper bounds on its four short lengths, lower bounds on the twelve cross lengths and a certified interval for each retained unit vector. The function can return an exclusion, the candidate orbit, or an open box. To use a conclusion on a union of length branches, every branch still allowed must be covered.

1. If the contraction rate passes, compute the joint error from the last interval residual. This step encloses every compatible completion even if the extended equation has a nonphysical fixed point.
2. A full reference distance bound gives orbit classification by the [local theorem](../arcglobal/README.md). For matching part of a reference, use the [partial alignment comparison](../completion/README.md).
3. Around the proposed missing rows take coordinate intervals of the joint error radius. Enforce unit norm and intersect the squared chords with $[.5838^2,4]$. Test the short and cross conditions, the score, [centroid](../metricplus/CENTROID.md), energy upper bound and the 25 tangent gradients. A contradiction at any one test excludes the box. Broad or indeterminate bounds leave it open.
4. An independent [trial inequality](README.md#interpolating-two-endpoint-estimates) can remove the additional chord restrictions from a successful estimate. This often avoids the formal mesh described in the solver proof.

Run the following after the prerequisites of the [box proof](BALLS.md).

~~~sh
python -B anchors/solver.py
python -B anchors/prune.py
~~~

The tests start at zero on four closed boxes of half-width .0001 in all 39 coordinates. They reach the candidate classification and also verify the independent normalized-trial enclosure. For the other eight examples shift the first coordinate of the indicated free row by either sign of .06 and use half-width .000001. These boxes are rejected under the stated chord guards by centroid, cross distance or force balance.

## Most useful missing step

A sufficient target is to drive the [normalized error](../lens/UNION.md) down to one or exclude the region. The [degree-one argument](../lens/GRAM.md) uses part of the harmonic square left over in the energy inequality. The higher degrees remain available, with their full positive semidefinite constraints. A region meeting the local theorem can be closed without separating the very close energies of the candidate and the 9050 saddle by interval minimization. A second target is to force just the relevant 17 retained rows close, using their 136 mutual dot products and the partial-matching check. The seven independent diagonal choices give a common set of distance tests to share between branches. One can try these inequalities before splitting a length, and use the explicit inverse after a branch has located the retained rows.

Local elimination down to [16 parameters](../stiffness/SLICE.md) is available on small slices anywhere in the competitive region. The radius .00005 in that theorem is a serious limitation for a global cover. The theorem supplies neither a global choice of positive subspace nor an additional 31-coordinate saving on top of the 39-coordinate chart.

At present no bound on the number of open subregions needed for this last step has been established. The cost of the available replay gives no justified extrapolation to a complete proof in one day.

## A precise sufficient inequality for the open step

There is a way to state the last step using only strict positivity, even though the target minimum has a continuous rotation orbit. For each of the 14 common matchings, in the full reduction, take any of the closed length branches from the [contraction construction](SOLVER.md). Branches can be merged whenever the merged bounds have a verified contraction rate below one. Use the single projection gauge from [the domain bound](README.md#a-bounded-39-dimensional-search), allowing the boundary of the meridian and modulus bounds. Restrict the retained rows to pair distances at least .5838. This is a compact set.

Write $X$ for the 25 rows obtained by adjoining the **extended** fixed point of the branch to the retained tuple. It depends continuously on the 39 inputs because the iteration is uniformly contracting on the product of balls and has continuous coefficients here. To allow arbitrary outputs of the extension, define
$$
 l_{ij}=\max(.5838,|x_i-x_j|),\qquad
 G_i=\sum_{j\ne i}\frac{x_j-(x_i\cdot x_j)x_i}{l_{ij}^3}.
$$
Use the closed subset where the extended tuple has aligned distance **at least .34** from the candidate reference under every relabelling and orthogonal transformation. This condition is closed by compactness of the orthogonal group. On this subset a sufficient goal is
$$
 \sum_i (|x_i|^2-1)^2
 +\sum_{i<j}(.5838-|x_i-x_j|)_+^2
 +\sum_i |G_i|^2
 +\left(\sum_{i<j}l_{ij}^{-1}-243.812760299\right)_+^2>0. \tag{1}
$$
One can further restrict each branch to its chord inequalities, matching score at most .85, the appropriate [template constraints](../refined/FRAME.md) and any other closed necessary tests. At a different global minimizing orbit the local theorem forces distance greater than .3444, and one matching and length branch has the true unit tuple as its extended fixed point. Each term in (1) would vanish there. Thus proving (1) on the required domains would imply global optimality and uniqueness. This implication does not require the numerical value of the exact minimum.

If this sufficient inequality holds on a nonempty closed branch it has a strictly positive margin by compactness. Near the artificial distance cutoff .34 the [enlarged local radius .3444](../arcglobal/README.md) applies. The residual estimate lets fixed point enclosures shrink with a retained box by increasing the iteration count and interval precision. There is still no proved lower bound on the margin in (1), and the example verifier does not enumerate these branches.
