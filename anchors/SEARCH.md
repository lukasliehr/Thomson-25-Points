# What remains in the continuous comparison

For each surviving map, use the [ordered matchings](README.md) of four disjoint directed edges. Given a matching, let $K$ be the 21 retained rows. In the rotation gauge there is a bounded domain in 39 real coordinates. For a global minimizer at least one choice has score less than .85. A minimizer satisfies the stationary equations and $E\le E(P_0)$, where $P_0$ is the exact reference tuple used as a feasible upper bound.

The remaining task is to cover this domain by regions which each prove impossibility or imply the candidate orbit. Equivalently, one can work with a covering in correlated lengths, using the [common template](../refined/FRAME.md) to align possible triangulations. The available certificates do **not** give that covering. The size of a 39-dimensional grid at a small fixed scale grows as the inverse step size to the 39th power.

## A verifier for one box

[prune.py](prune.py) combines the trial-independent [contraction](SOLVER.md) with one-sided tests. Its hypotheses include one specified matching, upper bounds on its four short lengths, lower bounds on the twelve cross lengths and a certified interval for each retained unit vector. The function can return an exclusion, the candidate orbit, or an open box. To use a conclusion on a union of length branches, every branch still allowed must be covered.

1. If the contraction rate passes, compute the joint error from the last interval residual. This step encloses every compatible completion even if the extended equation has a nonphysical fixed point.
2. A full reference distance bound gives orbit classification by the [local theorem](../softplus/README.md). For matching part of a reference, use the [partial alignment comparison](../completion/README.md).
3. Around the proposed missing rows take coordinate intervals of the joint error radius. Enforce unit norm and intersect the squared chords with $[.5838^2,4]$. Test the short and cross conditions, the score, [centroid](../metricplus/CENTROID.md), energy upper bound and the 25 tangent gradients. A contradiction at any one test excludes the box. Broad or indeterminate bounds leave it open.
4. An independent [trial inequality](README.md#interpolating-two-endpoint-estimates) can remove the additional chord restrictions from a successful estimate. This often avoids the formal mesh described in the solver proof.

Run the following after the prerequisites of the [box proof](BALLS.md).

~~~sh
python -B anchors/solver.py
python -B anchors/prune.py
~~~

The tests start at zero on four closed boxes of half-width .0001 in all 39 coordinates. They reach the candidate classification and also verify the independent normalized-trial enclosure. For the other eight examples shift the first coordinate of the indicated free row by either sign of .06 and use half-width .000001. These boxes are rejected under the stated chord guards by centroid, cross distance or force balance.

## Most useful missing step

The first target is a **uniform bound on deformation away from the reference configurations** on the remaining maps. One way to test such a bound is to price a violation of one of the [linear measurements](../softplus/ENTRY.md) with the labelled harmonic and angle comparison. A region meeting the local theorem can be closed without separating the very close energies of the candidate and the 9050 saddle by interval minimization. A second target is to force just the relevant 17 retained rows close, using their 136 mutual dot products and the partial-matching check. The seven independent diagonal choices give a common set of distance tests to share between branches. One can try these inequalities before splitting a length, and use the explicit inverse after a branch has located the retained rows.

Local elimination down to [16 parameters](../stiffness/SLICE.md) is available on small slices anywhere in the competitive region. The radius .00005 in that theorem is a serious limitation for a global cover. The theorem supplies neither a global choice of positive subspace nor an additional 31-coordinate saving on top of the 39-coordinate chart.

At present no bound on the number of open subregions needed for this last step has been established. The cost of the available replay gives no justified extrapolation to a complete proof in one day.
