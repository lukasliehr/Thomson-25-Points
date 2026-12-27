# An absolute-value test for angular closure

**Three verified restrictions on the two central maps.** For any global
minimizer in the labeling of the [surviving words](../../refined/left.txt),
with indices starting at zero, the following inequalities hold.

| Map | Necessary chord bounds |
|---|---|
| 59 | \(r_{0,1}<.885,\quad r_{20,24}<.885\) |
| 60 | \(r_{0,1}<.880\) |

The result for map 60 sharpens the
[earlier bound](../../cells/README.md#certified-partial-restrictions-on-430)
\(r_{0,1}<1.010\). Each certificate uses one edge restriction on an otherwise
unsplit map. On 59 a verified automorphism of the word carries edge \((0,1)\)
to \((24,20)\). Neither map is excluded.

The hypotheses are those of the [spline comparison](../../consistency/README.md),
including the chord ranges by graph distance and the circumradius bound .607.
No projection condition, local neighborhood, nondegeneracy of a diagonal, or
unproved larger ball enters this test.

## Verification

Run the following command from the project root on a proof machine, using
Python's standard library and a C++20 compiler supporting signed 128-bit integers.

~~~sh
python -B bridge/stress/check.py
~~~

[check.py](check.py) reads the words from the 19-map list and the witnesses
[slab59_885.xz](slab59_885.xz) and [slab60_880.xz](slab60_880.xz). The
[integer checker](verify.cpp) verifies the two bounds on each slab. Both
numerators use denominator \(2^{42}\).

| Slab | Lower energy numerator | Fixed score upper numerator without the new terms | Triangle boxes |
|---|---:|---:|---:|
| Map 59, \(r_{0,1}\ge .885\) | 1072302486000096 | 1072180641297808 | 2,427,916 |
| Map 60, \(r_{0,1}\ge .880\) | 1072304399929327 | 1072220310960345 | 2,473,240 |

The lower bounds exceed \(U=243.8127603\) by more than .000597 and
.001032 respectively. Both upper bounds lie below \(U\). These upper
bounds use independent admissible samples of each face and nonedge to
lower-bound their separate maxima. They say nothing about other choices of
the original spline coefficients.

## The inequality

Let \(f=(i_0,i_1,i_2)\) be in cyclic order. Write \(r_j\) for the side opposite
\(i_j\), \(s_j\) for the corresponding signed angle from the
[graph comparison](../../graphs/README.md), and
\(\theta_{f,i_j}=s_{j+1}+s_{j+2}\) with indices read modulo three.
For \(e\) opposite \(i_j\) take \(\sigma_{fe}=\operatorname{sgn}(i_{j+1}-i_{j+2})\).
Choose real numbers \(a_i,b_e,c_f\), and set
\[
  z_f=c_f+\sum_{i\in f} a_i\theta_{f,i}
          +\sum_{e\subset f}\sigma_{fe} b_e r_e,
  \qquad C=2\pi\sum_i a_i + \sum_f c_f .
\]
At every realization, \(\sum_f z_f=C\) by vertex closure and shared lengths.
For any distinguished face \(h\) this proves
\[
  |C|+\sum_{f\ne h}|z_f|-|z_h|\ \ge\ 0.
\]
Indeed \(z_h=C-\sum_{f\ne h}z_f\). Thus add the negative absolute value
to the function maximized on \(h\), the positive absolute values to the
others and subtract \(|C|\) from the final lower bound. Sum as many such
inequalities as desired, each with its own coefficients and distinguished face.
All maxima still have at most three variables.

The absolute value detects incompatible deviations
even when all mean angles and lengths match. For example, the expected
absolute deviation on one face cannot exceed the sum of those on the other
faces when \(C=0\). The penalty grows linearly far from the fitted center.
No positive-matrix test is necessary. A further exact variant allows
\(b_e r_e\) to be replaced by any function of the common length with opposite
signs across its two faces. This variant was not used for the stored result.

## Directed arithmetic

The decompressed file begins with the 9,826 signed little-endian 32-bit
integers of the 24-column spline witness at scale \(2^{26}\). The rest is text.
After the count 46, each line gives the zero-based distinguished face followed
by 25 vertex, 69 edge and 46 face coefficients at scale \(2^{42}\). The order
is that of [graph.h](../../cells/graph.h). The verifier checks the actual
constant \(|C|\) for each row by directed arithmetic. The sum of the 46
allowances is 499 on map 59 and 433 on map 60, in units of \(2^{-42}\).

For a box, enclose the argument of an absolute value in \([u-r,u+r]\).
The interval includes all rounding of its value at the midpoint. For
\(-|z|\) use the supporting affine upper bound of slope \(-\operatorname{sgn}(u)\),
choosing either sign at zero. For \(+|z|\) with fixed sign the expression is
already affine. Otherwise take a rounded slope \(d\) close to \(u/r\) and
use
\[
 |z|\le |u|+d(z-u)+\Delta,\quad
 \Delta=\max\{|u+r|-dr,\ |u-r|+dr\}-|u|.
\]
This follows by convexity and the two endpoint tests. The checker rounds
\(\Delta\) outwards. It adds all slopes to the angular and side derivative
coefficients *before* taking the absolute values in the mean-value bound,
so cancellation between prices is retained. The nonnegative intercept
allowances enter that same bound. The depth fallback includes the full box
upper bound. All geometry, Legendre polynomial enclosures, original splines,
Delaunay sign tests and nonedge checks reuse the directed code in
[cells](../../cells/bounds.h) and [consistency](../../consistency/proof.h).

## Numerical discovery

These experiments use the portable optimizer from revision 03501cc as
adapted in [model.h](model.h). The numbers below are floating-point scores
relative to \(U\). Only replaying a complete integer certificate can prove a
bound. The unconstrained map uses the larger projection cutoffs during the search
and has negligible fitted projection weight. The slab fits use energy alone.

| Region | Spline fit | Fixed directions | Fitted directions with finer rescore |
|---|---:|---:|---:|
| 59, \(r_{0,1}\ge .885\) | −.00677 | +.00221 | +.00342 |
| 60, \(r_{0,1}\ge .880\) | −.00725 | +.00218 | +.00351 |
| Whole 60 | −.05482 | −.04816 | −.04784 |
| 60, all edges within .100 of the candidate, rounded outward to .005 | −.02397 | −.01752 | −.01754 |
| 60_1010100011 | −.02719 | −.02278 | −.02268 |

The smoothed fit yields sample marginals on each face. Stack the three
angles and three shifted lengths \(.8-r_j\) of one face into \(y_f\). Let \(A_f\) be the
corresponding columns of the 94 equations, and center the sample means by
an orthogonal projection onto those equations. For one target face, choose
\(w\) to make
\[
 \frac{\sum_{f\ne h}\sqrt{w^T A_f V_f A_f^T w}}
      {\sqrt{w^T A_h V_h A_h^T w}}
\]
small, with \(V_f\) a regularized covariance of \(y_f\). This is a search
heuristic. [diagnose.py](diagnose.py) alternates a generalized eigenvector
step with reweighting by the current standard deviations. First fit a
nonnegative scale per direction, then free the 94 coefficients per
direction. In fitting, replace \(|z|\) by \(\sqrt{z^2+d^2}-d\) with
\(d_h=\sum_{f\ne h}d_f\). The triangle inequality in two dimensions still
applies. The integer checker discards the smoothing and uses plain absolute
values. The numerical maximizer can miss peaks.

The following commands reproduce proposals in a new scratch directory.
They require the search environment, run serially and may change slightly
with the compiler or math libraries. The archived inequality can be checked
without running any of them.

~~~sh
d=$(mktemp -d)
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python -B bridge/stress/demo.py "$d" 60:100 60 59 60_1010100011 --wide --build
python -B bridge/stress/diagnose.py "$d" 60_w100 60 59 60_1010100011 --build
python -B bridge/stress/hinge.py "$d" 60_w100 60 59 60_1010100011 --build --control --reg .00008 --scale .003 --eps .02 --rounds 45 --name sharp
python -B bridge/stress/train.py "$d" 60_w100 60 59 60_1010100011 --build --rounds 25
python -B bridge/stress/slab.py "$d" 885 --map 59 --rounds 40
python -B bridge/stress/certify.py "$d" --map 59 --cut 885 --eps 58
python -B bridge/stress/slab.py "$d" 880 --map 60 --rounds 40
python -B bridge/stress/certify.py "$d" --map 60 --cut 880 --eps 50
~~~

A separate pilot augmented the vector Gram matrix with oriented normals
\(n_{ij}=x_i\times x_j\). It used \(n_{ij}\cdot n_{ik}=t_{jk}-t_{ij}t_{ik}\)
and \(n_{ij}\cdot x_k + n_{ik}\cdot x_j=0\) around each vertex.
The [Schur-complement implementation](lift.h) also prices an independent
scalar Gram square in the edge products to cancel off-face products. On
the full maps 60 and 59 the added scores were only .000084 and .000063
after 40 rounds. The angular comparison above is independent of that pilot.
