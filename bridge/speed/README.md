# Fast directed verifier for projection certificates

[price.cpp](price.cpp) accepts the same binary batches and returns the same
seven fields as [lens/price.cpp](../../lens/price.cpp). The fourth field is a
new lower numerator on the same scale \(2^{42}\). The last field counts
boxes visited in the face proof. Each verifier has its own ledger because
the two bounds generally differ. Either can check the same certificate.

Use GCC on x86-64 with AVX-512F, the default GNU assembler syntax and IEEE
binary64. On the verification host, from the project root, build with

~~~sh
g++ -std=c++20 -O3 -march=native -ffp-contract=off -fno-math-errno \
    bridge/speed/price.cpp -o WORK/price
~~~

Pass the executable to [union.replay](../../lens/check.py) after loading
the cover. The usual leaf test, including the projector rounding allowance,
is unchanged. Never enable fast math. No optimizer or math library
approximation to an angle enters the proof.

Two optional extensions are used for [the shorter replay](../../finish/README.md).
With `-DN25_SUPPORT` replace .607 by .584 throughout the face-domain
test, its second derivative bounds and the independent sample audit.
This follows from [support above .812](../../globalplus/SUPPORT.md).
The older pure-energy format is adapted by setting the projection
weight to zero. In that case the input includes all 231 nonedge
intervals after the 69 edge intervals, in the same graph order.

## What is bounded

The hypotheses, harmonic squares, pressure signs, transfer cancellation
and graph-distance ranges are those of the
[spline comparison](../../consistency/README.md). As in
[the projection comparison](../../lens/README.md), for each pair define

\[
 g(r)=\sum_{\ell=1}^{13} z_\ell P_\ell(1-r^2/2)-1/r,
\]

where \(z_\ell\) is the corresponding factor dot product. Include
\(-2\beta\widehat H_{ij}\) in \(z_1\). We upper-bound \(g\) on a
nonedge and, on a triangular face, the function

\[
 f=\sum_{i=0}^2 \big(q_i(r_i)+\mu_i(r_i)s_i\big),
 \qquad q_i=g_i/2+\operatorname{sign}_i W_i,
 \qquad \mu_i=\lambda_j+\lambda_k+V_i.
\]

Here the sign and the two multipliers refer to the edge opposite corner
\(i\). The domain is the product of the three chord ranges restricted by
the circumradius bound .607. The resulting maxima are each rounded **up**
to a multiple of \(2^{-42}\). The old integer operations for the constant,
factor dot products, projection coefficients, scaling and final subtraction
give the following comparison, with \(M\) denoting the upper estimates
and \(m\) the returned integer.

\[
 E-\beta\left(22-2\sum_{i<j}\widehat H_{ij}x_i\cdot x_j\right)
 \ge 2\pi\sum_i\lambda_i-\tfrac12\sum_\ell\|Y_\ell\|_F^2
      -22\beta-\sum_{\rm faces}M_f-\sum_{\rm nonedges}M_{ij}
 \ge m/2^{42}.
\]

## A bound using just the diagonal second derivatives

Consider a box with center \(m\) and half-widths \(h_i\), and write
\(r_i=m_i+h_i t_i\), \(-1\le t_i\le1\). Suppose
\(K_i\ge0\) and \(K_i\ge -h_i^2 f_{ii}/2\) throughout. Then
\(f+\sum_i K_i t_i^2\) is convex in each coordinate separately. Successive
linear interpolation gives

\[
 f(t)\le \operatorname{multilinear}(f(v): v\in\{-1,1\}^d)(t)
        +\sum_i K_i(1-t_i^2).
\]

Any upper bounds on the vertex values work. A first bound is the largest
vertex upper bound plus \(\sum_i K_i\). For a sharper one, eliminate one
coordinate at a time. If its two endpoint bounds are \(u,v\), replace them by

\[
 \max(u,v)+\frac{(4K-|u-v|)_+^2}{16K}.
\]

The correction is zero when \(K=0\). This maximizes the line between the
endpoints plus \(K(1-t^2)\). For the other coordinates, the interpolation
weights are nonnegative and sum to one, so replacing each endpoint pair
by its own maximum is valid. [arc](polynomial.h) uses an upper rounding
of \(4K+\min(u,v)-\max(u,v)\) before the positive part. On bisecting one
coordinate the corresponding curvature allowance can be divided by four.

Only these upper estimates finish boxes. The running best sample and the
requested tolerance decide **when** to stop. Every terminal upper estimate
is retained, even for an early stop at the depth limit. The largest of them
is returned. A discarded box must be impossible by the domain test below.

## Chord functions

[polynomial.h](polynomial.h) splits the side ranges at .60, .65, ..., 1.15
and at .83. It splits nonedges into intervals of length at most .05.
The polynomial pieces of the splines have degree at most two. The Legendre
recurrence on \(1-(m+ht)^2/2\) gives interval coefficients through degree
26. To include the reciprocal cost use the odd degree 17 Taylor polynomial
of \(-1/(m+ht)\), writing \(x=h/m\le1/20\). The remainder is

\[
 -\frac{x^{18}t^{18}}{m(1+xt)}\le0.
\]

For an upper value, the upper endpoints of the polynomial coefficients
suffice after adding the sum of widths at odd powers to the constant.
The Horner calculation uses \(|t|\), reversing odd signs for \(t<0\).

For curvature we bound the **actual** second derivative. Half the absolute
second derivative of the remainder in \(t\) is bounded by

\[
 \frac{x^{18}}{m}\left(\frac{153}{1-x}+\frac{18x}{(1-x)^2}
                         +\frac{x^2}{(1-x)^3}\right)<2^{-65},
\]
since \(m\ge.58\). With interval coefficients \(p_j\), the upper bound
on minus half the second derivative is
\(-\inf p_2+\sum_{j=3}^{26}\binom j2\max |p_j|+2^{-65}\).
This remains valid for an edge with half the reciprocal cost. Since the
actual functions are continuous at a knot, adjacent pieces may share a
vertex upper bound. The derivatives on each piece are one-sided at its
endpoints.

## Triangle geometry

[face.h](face.h) precomputes interval bounds on the products of complete
knot intervals, and uses these also for the clipped intervals of a leaf.
With \(a=r_i^2,b=r_j^2,c=r_k^2\) in cyclic order set

\[
 D=4bc-(b+c-a)^2-abc,\qquad
 \rho=4bc-(b+c-a)^2-abc/.607^2 .
\]

Admissibility requires \(\rho\ge0\). The expression
\(-\rho_{ii}/2=2(3a-b-c)+bc/.607^2\) is multi-affine in the squared
sides, so its maximum is bounded at the eight corners. The interpolation
bound now gives an upper bound on \(\rho\) over the box. A negative
bound discards it. On every surviving full knot box the code verifies
\(D>0\) at all eight corners. This suffices since \(D\) is concave in
each squared side separately. The signed angles are therefore smooth on
the entire box, with

\[
 s_i=\arcsin\frac{b+c-a}{r_jr_k\sqrt{4-a}}.
\]

Let \(r=r_i\) and put

\[
 A=r\frac{b+c-a}{4-a},\quad B=r+\frac{b-c}{r},\quad
 C=r+\frac{c-b}{r},\quad Z=\frac{r(2(b+c-a)-bc)}D.
\]
The derivatives with respect to \(r\) of \(s_i,s_j,s_k\) are
\((A-2r,B,C)/\sqrt D\), respectively. This follows by differentiation
and \(B+C=2r\). Also \((D^{-1/2})'=-ZD^{-1/2}\). Thus the second
derivative of the angular sum is

\[
 \frac{\mu_i(A'-AZ)+(\mu_j-\mu_i)(B'-BZ)
      +(\mu_k-\mu_i)(C'-CZ)+2\mu_i'(A-2r)}{\sqrt D}.
\]
Here \(A'=(b+c-a)/(4-a)+2a(b+c-4)/(4-a)^2\),
\(B'=1+(c-b)/a\) and \(C'=1+(b-c)/a\). We use \(\mu_i''=0\) inside
each knot interval. The code encloses the four coefficients of the
negated expression, multiplies by the price intervals and \(h_i^2/2\),
and adds the chord curvature before taking the positive part.

Near the circumradius boundary the face bound may use \(f+\theta\rho\)
in place of \(f\). Any finite \(\theta\ge0\) works. Its vertex bounds and
curvature allowances are formed by adding the corresponding multiples of
those for \(\rho\). The proposed multiplier is chosen with ordinary
floating point and checked for range before use.

## Arithmetic and checks

[round.h](round.h) uses the EVEX round-up mode on scalar addition,
multiplication, division and fused multiply-add, and both directed modes
on square root. Negation converts an upper bound to a lower bound. The
instructions are written explicitly to preserve the direction even when
the compiler could otherwise identify differently rounded expressions.
The executable rejects flush-to-zero and denormals-as-zero modes. All
inputs and output magnitudes are checked. Normalized subdivision
coordinates are dyadic with at most 17 bisections. The raw spline data
are at scale \(2^{-26}\), so the small integer multiples, differences
and signed endpoint multipliers formed before interval operations are
exact binary64 values.

For the inverse sine the old [integer enclosure](../../cells/enclose.h)
tabulates values at \(i/2^{15}\). For a nonnegative argument in the
next interval, bound the increment from the left endpoint by multiplying
the argument increment by the two endpoint bounds on
\(1/\sqrt{1-x^2}\). This uses monotonicity of the derivative. The argument
increment is exact by Sterbenz's lemma or subtraction of zero. Negative
arguments use oddness. The index is range-checked. Geometry cache hits
compare all three exact integer chord coordinates.

Defining `SPEED_AUDIT` adds [an independent check](audit.h). Each face and
nonedge supplies its own admissible sample, evaluated from the input by
the original fixed-point interval arithmetic and the direct formulas.
Each sample's lower value must be at most the corresponding computed upper
bound. These samples also give an upper bound on the best possible dual
score at the given coefficients. They do not prove coverage. The complete
interpolation and subdivision argument above supplies that proof.

Run `python -B bridge/speed/compare.py` on the verification host. The
default compares the full revised map 66 ledger and 64 deterministic
random leaves from each of the three [lens batches](../../lens/UNION.md).
`--size N` limits each batch to a sample of size N. The audit requires
the same output with and without instrumentation. It checks every sample
against its own bound. A difference between two lower bounds is a measure
of tightness, and by itself cannot validate the bound.

The comparison on the AMD EPYC 9355P verification host tested 1,646 leaves.
All 455,942 fixed-point sample checks passed. In these tests the fast lower
bound exceeded the original one by between .00001484 and .00111261.
Each gap from the fast lower bound to the independent upper score was less
than 45.61 times the selected tolerance. To time both checkers on the same
12 deterministic random leaves, use
`python -B bridge/speed/compare.py --benchmark --size 12`. On this host
the original verifier took 23.106 CPU seconds and the interpolation
verifier took 0.162 CPU seconds, including process startup and excluding
compilation. These are measurements. The proof does not assume them.

The optional [combined verifier](COMBINED.md) supports absolute values
of angular identities, side knots and opposite diagonal prices.
