# Absolute angles and opposite diagonals

[combined.cpp](combined.cpp) accepts one or more whitespace-separated
[angfast packets](../angfast/packet.py) on standard input. It returns one
line per packet with the energy numerator, face boxes, nonedge intervals
and the angular charge in units of \(2^{-42}\). Like
[the integer checker](../angfast/verify.cpp) it uses actual hull edges.
Use the same compiler and machine settings as for [the base verifier](README.md).

~~~sh
g++ -std=c++20 -O3 -march=native -ffp-contract=off -fno-math-errno \
    bridge/speed/combined.cpp -o WORK/verify
~~~

The packet loader is responsible for matching the map, subdivision,
references and projection weights to the input. It bounds every projection
coefficient to one unit on the \(2^{-42}\) grid, and the constant is rounded
up by at most four units. The C++ program uses these intervals. Every test
is conditional on the specified box. One inequality on a box says nothing
about coverage of the full map.

## Absolute values

Use the [angular identities](../stress/README.md), where the transfer on a
side may also include \(d_e|r_e-\kappa_e|\), with the same opposite signs as
the linear term. These transfers cancel exactly between adjacent faces.
The program deducts an upper bound on the constant \(|C|\) for each row.

For a positive atom \(|z|\) maximize the two signs implicitly. On one box,
for either sign, use the same upper vertex values \(|z(v)|\) and the larger
of the two curvature allowances. The [interpolation inequality](README.md)
then also holds for their maximum. For a negative atom, choose a scalar
\(p\) with \(|p|\le1\). Use \(-|z|\le p z\) on the entire box. The search
for this scalar is a heuristic and its range is checked explicitly. A
preliminary bound can always take \(p=0\). For a term
\(\sum_i a_i s_i\) the code bounds the absolute second derivative by the
sum of the magnitudes of the first three angular coefficient intervals from
the base verifier, weighted by \(|a_i|,|a_j-a_i|,|a_k-a_i|\).
The weights can be summed across atoms before applying the bound.

An absolute value with a negative sign can cross zero along a direction
of very small smooth curvature. When the remaining curvature allowances
are tiny or the largest would suggest splitting an almost exhausted
interval, the checker splits a widest remaining normalized interval.
The split choice has no role in the upper bound.

For an inner knot on an interval \(r=m+ht\), write \(\kappa=m+hs\),
\(-1\le s\le1\). Linear interpolation of \(|r-\kappa|\) exceeds the actual
function by

\[
 h(1-st-|t-s|)\in[0,h(1-t^2)].
\]

Indeed \(t(t-s)\le|t-s|\). Either sign of its coefficient is therefore
covered by adding \(h|d_e|\) to the quadratic interpolation allowance for
that side. This correction is recalculated at each subdivision, and is
zero if the interval is strictly on one side of the knot. This separate
one-dimensional estimate avoids differentiating at the cusp.

## Diagonal terms

Use the [opposite chord inequalities](../geometry/README.md) with the
thresholds \(c,c+.09,c-.09\). On an opposite pair each summand has the form

\[
 (p_1-p_0)r - \sum_j p_j^+(r-c_j)_+^2 -\sum_j p_j^-(c_j-r)_+^2 .
\]

The function is continuously differentiable. Its correction in the
normalized parameter of a chord interval of half-width \(h\) is bounded by
\(h^2\sum_j\max(p_j^+,p_j^-)\), using the lower second derivative bound
on each smooth piece. Several prices on the same pair are added.

On a triangle let \(a,b,h\) denote the cyclic lengths starting with the
common side. In the positive orientation write

\[
 u=\frac{2-(b^2+h^2)/2}{\sqrt{4-a^2}},\quad
 v=\frac{b^2-h^2}{2a},\quad n=\sqrt{1-u^2-v^2}.
\]
In the opposite orientation change the signs of both \(v,n\). This
reflection preserves the derivative norms. With the determinant \(D\) of
the base proof we have \(n^2=D/[a^2(4-a^2)]\), so the verified corner
minimum for \(D\) bounds \(n\) away from zero on each retained knot box.

For an interval bound on the second derivatives of \(Y=(u,v,n)\), with
\(R=\sqrt{4-a^2}\), use the following vectors in the order \(a,b,h\).
Write \(\partial^2_{\mathrm{diag}}\) for the three unmixed second derivatives.
\[
\begin{aligned}
 \nabla u&=(ua/R^2,-b/R,-h/R),&
 \partial^2_{\mathrm{diag}}u&=(u(4+2a^2)/R^4,-1/R,-1/R),\\
 \nabla v&=(-v/a,b/a,-h/a),&
 \partial^2_{\mathrm{diag}}v&=(2v/a^2,1/a,-1/a).
\end{aligned}
\]
Also \(n_i=-(u u_i+v v_i)/n\) and
\(n_{ii}=-(u_i^2+v_i^2+n_i^2+u u_{ii}+v v_{ii})/n\).

Let \(B=|Y-R_0-R_1(a-a_0)|\), \(A=\sigma C\cdot Y\), and let
\(W\) be the affine signed shift of the packet. Its face price

\[
 G(Y,a)=p_0 B-p_1 A
    +2\sum_j p_j^+ (B-c_j/2)_+^2
    +2\sum_j p_j^- (c_j/2+W-A)_+^2
\]
is convex jointly in \(Y,a\). All the prices are nonnegative and
\(\|C\|\le1\), verified by the input checks. Every subgradient in \(Y\)
has norm at most
\[
 L=p_0+p_1+4\sum_j\big[p_j^+(B-c_j/2)_+
                     +p_j^-(c_j/2+W-A)_+\big].
\]
[extra.h](extra.h) encloses this expression over the whole knot box.

Along coordinate \(i\), at any point \(x\), choose a supporting affine
function of \(G\) there. Its coefficient in \(Y\) has norm at most
\(L\), and \(a\) is affine in the chosen coordinate. The Taylor bound on
\(Y\) implies a lower supporting quadratic for the composite
\(G(Y(x),a(x))\) with remainder at least
\(-L\sup\|Y_{ii}\|\,|\Delta x_i|^2/2\). Adding back the corresponding
quadratic gives a convex function, since it has a supporting line at every
point. This proves the claimed interpolation allowance even when \(B=0\).
It does not require differentiating a norm at zero.

## Independent tests

On the verification host the following command checks the two published
angular slabs and the candidate diagonal box. A fourth synthetic input
combines both layers and activates inner knots. It is an arithmetic test
only. Additional compressed angfast packet paths may be appended.

~~~sh
python -B bridge/speed/combined_test.py --reference
~~~

The test compiles the fast verifier with and without
[the integer sample audit](combined_audit.h), requires identical outputs
and checks the upper and lower score ordering. The optional
`--reference` flag also replays the slower integer checker on each input.

The following comparisons use denominator \(2^{42}\). The last column
bounds the dual score at the supplied multipliers from above, by evaluating
a separate admissible sample in each maximization.

| Input | Integer checker | Fast checker | Sample upper bound |
|---|---:|---:|---:|
| Angular 59 | 1072302485999792 | 1072304495516377 | 1072316209725161 |
| Angular 60 | 1072304399929019 | 1072306183042383 | 1072316286732199 |
| Diagonal 60 | 1072300358316081 | 1072300419185004 | 1072301169024822 |
| Mixed arithmetic test | 1072150261734530 | 1072150380776920 | 1072151088536125 |

The integer column is for the combined packet format. Even a zero projection
has the one-unit rounding allowance in that format, explaining the small
differences from the two original angular slab numerators.
