# A line in 69 chord lengths

Let $E_0$ be the 69 edges of map 60 (catalog 430) in lexicographic order, and $P_0,P_1$ the candidate and 9050 reference tuples in their native labels. Use **chord lengths** $r_e$, with $a_e=r_e(P_0)$ and $v_e=r_e(P_1)-a_e$. Set
$$
 L_e(t)=a_e+t v_e,\qquad
 d_I(X)=\min_{t\in I}\max_{e\in E_0}|r_e(X)-L_e(t)|.
$$
The line need not consist of spherical configurations. Both implications below concern any global minimizer.

1. Place an actual hull triangulation in the [common frame](../refined/FRAME.md), then undo the permutation of map 60 to put the points in the indicated order. **If $d_{\mathbb R}(X)\le .036$, the configuration belongs to the candidate orbit.**
2. Choose **any labeling** of the 25 points, independently of the hull. **If $d_{[0,1]}(X)\le .028$, the same conclusion holds.** Thus it is enough to find even one matching passing this test. None of the 231 other chords is supplied to the test.

The second result uses the first. Run both from the repository root after the [local comparisons and map reduction](README.md).

~~~sh
python -B lens/corridor.py --jobs 8
python -B lens/unlabelled.py --jobs 8
~~~

## An entry test with no parameter search

For each edge let $d_e=r_e(X)-a_e$. At width $w$ the admissible $t$ form an interval from $|d_e-t v_e|\le w$, possibly empty or all of $\mathbb R$. The interval for edge 16 is bounded since $v_{16}>0$. By pairwise intersection of intervals, membership in the infinite tube is equivalent to
$$
 |v_i d_j-v_j d_i|\le w(|v_i|+|v_j|)\qquad(i<j).
$$
For two nonzero slopes divide by their product in absolute value and compare the two interval centers and half-widths. A zero slope is tested against edge 16. For the segment also require
$$
 \min(0,v_i)-w\le d_i\le\max(0,v_i)+w
$$
at each index so every interval meets $[0,1]$. These comparisons work with closed endpoints. The function **accepts** in [corridor.py](corridor.py) uses outward arithmetic on intervals of chords. It checks the infinite tube by default and the arbitrary-label version with the segment option. Failure can be inconclusive. Conversely, for a different minimizing orbit in the common labels at least one of the 2,346 pair tests at width .036 is strictly violated.

## Excluding all but two words on the line

Use [support](../globalplus/SUPPORT.md) and [the nonedge bounds](../joint/README.md). In the common labeling, edges 66 and 16 of the template occur on every map. Indexing starts at zero. The first slope is negative and the second positive. The lower endpoints $L_e(t)-.036$ at $t=-2.50$ and $t=3.60$ respectively exceed the cofacial upper bound 1.168. Monotonicity removes the two unbounded tails.

On each of the closed intervals of length .01 between these limits, the verifier tests whether a template chord missing from a given triangulation has upper endpoint below .925. Such a chord would have to be an edge. This excludes 17 maps outright and also excludes map 59 through $t=.50$.

To shorten the remaining ranges consider the actual edge of length $a$ with neighboring sides $b,c$ on each of its two incident faces. The [signed angle sum](../graphs/README.md#turning-angular-identities-into-a-lower-bound) is nonnegative. Since arcsine is odd and increasing, and both arguments contain the same positive factor $1/\sqrt{4-a^2}$, this implies
$$
 \sum_{\text{two faces}}\frac{b^2+c^2-a^2}{bc}\ge0 .
$$
Each summand decreases with $a$ and increases with $b,c$ on the tested boxes. For example, the derivative with respect to $b$ has sign $b^2+a^2-c^2$, which is positive even with $b=.58$ and the extremal bounds for $a,c$. The checker uses the smallest diagonal and largest neighboring sides. On $[-2.50,-1]$ the sum is negative for edge 66 on map 60. On $[2,3.60]$ it is negative for edge 16, whose two incident faces agree on 60 and 59. Each interval of length .01 passes the corresponding comparison.

## The finite panels

On 60 take the 18 sixths of $[-1,2]$. On 59 take the sixths of $[1/2,4/3]$, the twelfths of $[4/3,5/3]$ and the sixths of $[5/3,2]$. For every actual edge in $E_0$, take the interval hull of $L_e(t)\pm.036$, round outward in thousandths and intersect with the global edge domain. The extra edge on map 59 retains the whole domain. Apply the [projection comparison](README.md#a-linear-inequality-for-distance) to each panel. Its strict upper bound on projection error lies below the applicable [cutoff](../arcglobal/ENTRY.md) for reference 0, reference 1 or their midpoint. The panel test is made in the actual graph labeling after transporting the reference. This proves the first implication.

The [18 records](ray.xz) and [11 records](other.xz) each use 9,828 integers, with multiplier numerator, reference index (2 denotes the midpoint), then the spline witness. The tolerances are 6 and 1 millionths, respectively. The signed encoding and byte planes are as in [the covers](README.md), without taking differences or adding a header.

## Removing the correspondence on the segment

[unlabelled.py](unlabelled.py) partitions $[0,1]$ into closed tenths. In each tenth, every template chord with upper endpoint below .925 must be an actual edge. Every chord with lower endpoint above 1.168 must be absent. For each of the 19 verified cyclic words, enumerate every bijection from the template labels to the word labels consistent with these conditions. At each step a possible image of the next label must be unused, must have at least the number of mandatory neighbors, must be adjacent to each already mapped mandatory neighbor and must avoid mapped forbidden neighbors. Trying every remaining image proves coverage by induction. The vertex order only affects running time.

Transport each cyclic link back into the template labels. Start each link at its smallest neighbor and compare the whole set of links with the simultaneous reversal. Identical canonical lists give exactly the same labelled problem. Two lists already have the required correspondence for the first implication on 59 and 60. For each of the ten additional lists keep the entire interval spanning the tenths in which it was seen. This enlarges the necessary set. The verifier checks a complete subdivision of each such interval, **21 panels** altogether.

For each panel use the same comparison at width .028, now also intersecting each measured nonedge with $[.925,2]$. This extra measurement replaces the individual graph-distance bound for that nonedge. Every unmeasured nonedge retains its usual bound. The verifier checks the price in the labels of the actual word, using the inverse of the computed bijection to permute the reference rows. The [additional data](any.xz) have one header row of panel endpoints in hundredths for each of the ten placements, followed by the difference and plane encoded 9,828-integer rows in panel order. The reference index comes first, then the multiplier numerator and the spline witness. The tolerance is 2 millionths. The two implications together use 50 numerical comparisons and 276,284 bytes of compressed witnesses.
