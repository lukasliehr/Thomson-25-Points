# Local tests in all fourteen common charts

Take any of the [14 rows](choices.txt) in the [common template](FRAME.md). Use one of the four references in [the local classification](../softplus/README.md). This gives **56 combinations**. On the candidate and 9050 transport the labels using word 60, on 429 use word 59 and on 6066 use word 1320. The checker verifies the catalog identifications. It pulls a common row back by the inverse of the [template permutation](frame.txt) to read the reference data.

Run after the four-anchor estimates, [support comparison](../globalplus/SUPPORT.md) and [partial matching theorem](../completion/README.md).

~~~sh
python -B refined/local.py --jobs 4
~~~

## All rows in the displayed orientation

For every combination, the reference score is below .46. Suppose a global minimizer satisfies the indicated matching constraints (short lengths at most 1.175, score at most .85) and admits a common alignment of the corresponding 21 retained rows within joint chord distance **.0048** of the reference. Then the full minimizer is congruent to the candidate after relabelling. This includes the closed boxes of half-width **.0006** in each of the 39 coordinates in the [reference gauge](../anchors/BALLS.md).

The verifier uses the [retained Hessian block argument](../anchors/BALLS.md#larger-balls) with operator bound 20, testing positivity for every block. The meridian derivative and stereographic chord identity turn the input half-width into a joint retained bound. The actual poles and meridians can vary between tests. In all cases the gauge takes the smallest retained label as pole and the first other retained reference point with absolute height less than .615 for the meridian.

There is also a direct check of [the global iteration](../anchors/SOLVER.md) on all 56 boxes of half-width .0001. For trial proposals take upper short and lower cross bounds rounded in hundredths and verify the resulting local reference inequalities. The verifier checks the rate below **.725**, starts from zero, normalizes the proposals and verifies the residual again with the unrestricted matching estimate. Thus the conclusions are valid without imposing the trial length cutoffs on a compatible minimizing tuple.

## Larger regions without matching conditions on the omitted points

For **55 of the combinations**, only a partial match of the 21 retained labels is needed. It suffices that the joint retained chord distance is at most **.0535**, which includes the 39-coordinate box with each half-width **.0067**. The four remaining points can start anywhere. There are no matching-score or edge-length hypotheses in this test.

For the first line of the matching file at reference 429 only, use the reversed directions of all four pairs in this larger test. Thus a different set of four points is omitted. The bounds for this reversed choice are **.0250** in retained distance and **.0030** for each input half-width. The unreversed choice still has the preceding smaller test. Simultaneously reversing all edges preserves the matching score because the cross lengths are transposed. It does change which rows must be close.

The proof is the [support and force cover](../completion/README.md) with four unknown points. The checks use 592,071 rectangle visits, including the first disjointness pass and internal nodes. The same Gram conversion gives an alternative trigger of $(2-\delta/2)\delta$ on the norm of the 210 unordered retained dot-product errors at any displayed retained radius $\delta$.
