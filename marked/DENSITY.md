# How many triangulation edges must be short?

Use the hypotheses and results in [README.md](README.md) together with the covering bound in [fan/cover.py](../fan/cover.py). Run `python marked/density.py` from the project directory. Its proof data are in `density.json`. This calculation uses Arb ball arithmetic from python-flint for real functions, in addition to rational polynomial arithmetic.

Triangulate each polygonal face of the convex hull without introducing new vertices. For any such triangulation the table gives a lower bound for the number of its 69 edges of length **strictly below** each threshold.

| Chord threshold | Minimum number | Maximum number at or above the threshold |
| ---: | ---: | ---: |
| 0.925 | 56 | 13 |
| 1 | 59 | 10 |
| 1.05 | 63 | 6 |
| 1.10 | 65 | 4 |
| 1.15 | 67 | 2 |
| 1.20 | 68 | 1 |

All pairs in the first row are exposed edges. Other rows count triangulation edges, which may include diagonals of polygonal faces.

## Geometry

The covering bound says \(\max_i n\cdot x_i>0.795\) for every unit vector \(n\). In particular the origin lies in the interior, and each supporting plane is at distance greater than \(0.795\) from the origin. Every triangulation triangle has Euclidean circumradius at most \(\sqrt{1-0.795^2}<0.607\), so its chords are below \(1.214\). There are 46 triangles by Euler's formula. Their radial projections partition the sphere.

For each triangulation edge the **sum of cosines of the two opposite Euclidean angles is nonnegative**. To see this, write the endpoints as \((p,\pm q,0)\) with \(p,q>0\), and the opposite vertices as \((u_\pm,v_\pm,w_\pm)\) with \(w_-<0<w_+\). The signs follow from the spherical triangulation. The supporting planes are \(u+\alpha_\pm w=p\), where \(\alpha_\pm=(p-u_\pm)/w_\pm\). Since both vertices lie on or below both planes, \(\alpha_+\ge\alpha_-\). For an angle opposite the edge, the cotangent is the ratio of a dot product to a cross-product norm,

\[
 \frac{p(p-u)}{q\sqrt{(p-u)^2+w^2}}
   = \operatorname{sgn}(w)\frac p q\frac{\alpha}{\sqrt{1+\alpha^2}}.
\]

The map \(x\mapsto x/\sqrt{1+x^2}\) is odd and increasing. Applying it once to \(\alpha\) and again to the cotangent proves the assertion, including equality for a diagonal between coplanar triangles.

For a triangle with chords \(a,b,c\), set \(A=a^2,B=b^2,C=c^2\), and

\[
 F=4AB-(A+B-C)^2,\quad \Delta=(F-ABC)/4,\quad
 W=4-(A+B+C)/2.
\]

Here \(F\) is 16 times the squared Euclidean area. Its circumradius bound gives \(F(1.214)^2\ge 4ABC\). The Gram determinant is \(\Delta\). Half the area of its spherical projection is

\[
 T=\arctan(\sqrt{\Delta}/W),\qquad
 \partial_a T=\frac{a(B+C-A)}{2(4-A)\sqrt\Delta}.
\]

For the area identity, put \(x=1-A/2,y=1-B/2,z=1-C/2\). The complex number of modulus one at the first spherical angle is \((x-yz+i\sqrt\Delta)/\sqrt{(1-y^2)(1-z^2)}\). Multiplying all three using \(\Delta=1+2xyz-x^2-y^2-z^2\) gives \(-(W+i\sqrt\Delta)/(W-i\sqrt\Delta)\). Spherical excess gives the stated formula since the area is between zero and \(2\pi\), and \(W>0\). Differentiation gives the displayed derivative. Thus \(\sum T=2\pi\).

## Energy and edge count

Fix a threshold \(D\) in the table. Use nonnegative coefficients \(h_\ell\) for \(1\le\ell\le13\), \(\mu\ge0\), a nonnegative piecewise linear function \(p\), and a real multiplier \(\lambda\). Write

\[
 H(a)=\sum_{\ell=1}^{13} h_\ell P_\ell(1-a^2/2),\quad
 g(a)=\tfrac12(\mu/a-H(a)+\mathbf1_{a<D}),\quad
 c_a=(B+C-A)/(2bc).
\]

The checker verifies two inequalities.

1. For \(0.925\le a\le2\), \(\mu/a-H(a)>c_n\).
2. On each admissible triangle,

\[
 \sum_{\rm cyclic}\big(g(a)-p(a)c_a\big)
   > c_f+\lambda(T-\pi/23).
\]

Sum the second inequality over triangles. The area correction sums to zero. The opposite-angle result permits dropping all terms subtracted with \(p\). Each edge appears twice. Add the first inequality for the 231 pairs omitted by the triangulation, whose lengths exceed \(0.925\) by the marked-pair result. The Legendre addition formula gives \(\sum_{i<j} H(|x_i-x_j|)\ge -\tfrac{25}2\sum h_\ell\). Thus the number of edges below \(D\) exceeds

\[
 46c_f+231c_n-\tfrac{25}2\sum h_\ell-\mu U.
\]

The checker chooses \(c_f\) to make this number equal to the claimed integer minus \(0.999\). Integrality completes the proof.

## Checking the inequalities

Each row gives integers `D` and `knots` in units of \(10^{-4}\), and `v` scaled by \(2^{36}\). Its entries in order are \(c_n+10^{-5}\), the 13 Legendre coefficients, \(\lambda\), the weights at the knots, and \(\mu\). The function \(p\) is zero below the first knot and interpolates its knot values linearly. At a breakpoint choose the branch to the right, with the last interval closed at its upper endpoint. The interval calculation checks the continuous extension of each branch to its closed interval. In particular at the threshold the right branch uses indicator zero.

For the first inequality the polynomial \(\mu-a(H(a)+c_n)\) is verified positive by Taylor expansion on subdivided intervals, bounding the nonconstant terms by the sum of absolute coefficients in the centered variable of radius one.

For the second inequality sort \(a\le b\le c\) and split each variable at the knots and threshold. A box may be discarded if it contradicts the ordering or circumradius constraint. For a box with strictly positive Gram determinant throughout, evaluate the difference of the two sides at its center, then add interval bounds for the three partial derivatives times the corresponding centered displacements. This encloses the difference by integration on the line segment from the center. For \(g'\), the numerator \(-\mu-a^2 H'(a)\) over \(2a^2\) is bounded by an exact centered Taylor expansion. The other derivatives use the displayed area derivative and the quotient rule for the cosines. Arb handles the remaining operations at 80-bit precision with outward error bounds. If the test fails or the determinant is inconclusive, bisect one side and check both children. Floating-point comparisons used to choose the side have no role in the sign tests.
