# Pointwise geometry and the distribution of chords

The [support comparison](SUPPORT.md) gives height greater than .812, face circumradius below .5838 and cofacial chords below 1.168. Every Euclidean angle in a hull triangulation lies strictly between $30^\circ$ and $120^\circ$.

[The pointwise theorem](RADIAL.md) gives simultaneous restrictions at each label of a minimizing 25-point Thomson tuple, including $19.14<V_i<19.917$, a projected operator norm below 26.473, and five lower bounds on the number of distant partners. It uses no hull enumeration.

The [conformal comparison](CURVATURE.md) gives curvature above 204.9 on every conformal orbit of distinct tuples without any energy cutoff. The [aggregate Hessian comparison](AGGREGATE.md) gives at least **30 eigenvalues above .25** at competitive stationary tuples and bounds the mean squared half-difference of the two eigenvalues at a point by 15.48. The [half-trace and boost comparison](SPREAD.md) then gives **31 eigenvalues above .056**. These estimates use only small rational checks.

The count result uses the [25-map theorem](../remaining/README.md). Every global minimizer satisfies **all five bounds** in this table.

| Chord condition | Minimum number of unordered pairs | Least verified margin numerator | Map giving the least margin |
|---|---:|---:|---:|
| $r<.760$ | 19 | 15128446733116288 | 60 |
| $r<.770$ | 24 | 66389391430236288 | 59 |
| $r<.780$ | 29 | 116680353948636288 | 1911 |
| $r>1.800$ | 30 | 80465547857436288 | 1320 |
| $r>1.850$ | 20 | 20192801763996288 | 2464 |

The denominator of each displayed margin is $10^7\,2^{42}$. All first-three-row pairs are exposed hull edges by the [short-chord theorem](../marked/README.md). The last two rows concern nonedges by the [cofacial bound](../marked/EDGE_BOUND.md). These are counts, without a prescribed matching or a claim that the pairs are disjoint. The results leave global optimality open.

## Replay

From the repository root, after the [separation proof](../marked/README.md), the first six commands use Python's standard library. The last command requires the verified input list and its geometric hypotheses, a little-endian Linux host and GCC with C++20 and signed 128-bit integers.

~~~bash
python -B metricplus/centroid.py
python -B metricplus/inertia.py
python -B globalplus/radial.py
python -B globalplus/curvature.py
python -B globalplus/aggregate.py
python -B globalplus/spread.py
python -B globalplus/counts.py --jobs 3
~~~

On Worldstream the direct pointwise checker took 4.3 seconds. The five counts took 68.5 seconds elapsed with three workers, using 117,672,312 triangle boxes and 8,391,133 nonedge intervals. The [count data](counts.xz) take 602,308 bytes.

## Modified energy

For each threshold let $N$ be the number of pairs satisfying the strict condition. Use the [labelled harmonic and angular inequality](../consistency/README.md) with a positive multiplier $\beta=b/1000$. Subtract $\beta$ times the indicator from the upper price $g_{ij}$ for each applicable pair. The resulting lower bound is for $E+\beta N$. The two incident faces each get half an edge price and each nonedge is used once.

The [driver](counts.py) checks exactly one record per threshold and input word and matches the input digest. Inside the XZ file each record starts with an ASCII line giving the graph identifier, cyclic word, threshold in thousandths, $b$ and tolerance in millionths. Next come 7,226 signed integers on scale $2^{26}$ in the [spline format](../consistency/README.md#the-new-variables). The terminal integer comparisons charge the full tolerance on a face and the tolerance divided by 200 on a nonedge, both rounded down to the $2^{42}$ grid. For the target count $k$ a lower numerator $n$ passes only if
$$
 10^7 n > [2438127603+(k-1)b\,10^4]\,2^{42}.
$$
Since $E<243.8127603$ by the feasible tuple, this proves $N>k-1$.

## Enclosing a discontinuous edge price

For a distant threshold $d$, [count.cpp](count.cpp) checks both closed intervals ending and starting at $d$ for each nonedge and subtracts $\beta$ only on the latter. At equality the former branch is the applicable upper price.

For a short threshold $d$, use the [directed arithmetic](../cells/README.md#directed-arithmetic) and [ordinary side and face evaluator](../consistency/proof.h) with a replacement for the polynomial evaluation. Write the chord as $m+h x$, $-1\le x\le1$. The smooth part is handled as usual. The correction is
$$
 Q(x)=-\beta\mathbf1_{m+h x<d}.
$$

If the midpoint is not certified strictly below the threshold, the checker uses zero on the whole segment as an upper comparison for $Q$. Otherwise it includes the value $-\beta$ at zero. If the entire segment lies strictly below $d$ the correction is constant. In every remaining case
$$
 Q(x)-Q(0)=x\,v_x,\qquad
 0\le v_x\le\frac{\beta h}{d-m}.
$$
Indeed, the only nonzero increment is $\beta$, and this requires $x\ge(d-m)/h>0$. This is a secant estimate from the center. The implementation multiplies numerator and denominator by 4096 for the range of its fixed-point division. The derivative interval of the smooth terms gives a second secant enclosure in each coordinate by integrating along the segment from the center. Adding the two slope intervals before taking absolute values is therefore valid even across a jump. No derivative at a discontinuity is used.

The restricted face domain, signed-angle identities and cancellation of shared-edge prices are unchanged. The integer witness checks are independent of any optimization or rounding strategy used to find the data.
