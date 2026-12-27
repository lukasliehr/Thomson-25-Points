# Direct Cartesian pair lower bounds for the next annulus

The [first radial interval](../weak/README.md) and
[second radial interval](../weak/OUTER.md) use the same pair inequalities.
The complete covers of the weak coordinates and the earlier separation
and local theorems are also required.

## Domain and chart selection

Use the [already proved neighborhoods](../cover/README.md). For the next annulus use the following chart windows and lower bounds.

| Label | Lower bound on \(\|z\|\) | Upper bound \(K\) |
|---|---:|---:|
| 0, 1 | .475 | .610 |
| 429, 6066 | .456 | .584 |

The lower bounds are valid since an alternative minimizing orbit must be farther than .47592 or .45661, respectively, and the conversion from the chart to joint chord distance costs at most a factor 1.00001. Use the same minimization of \(\chi/\kappa^2\) as in [wide](../../wide/README.md), with \(\kappa^2=4\log(1+K^2/4)\) and the displayed \(K\). The alias inequalities in [chart.py](../../wide/chart.py) are recomputed for the new windows. Using the earlier smaller radius as a lower bound for \(\chi\) when the multiplier \(1-\kappa_k^2/\kappa^2\) is negative remains valid. [gram.windows](gram.py) sets these windows in the current Python process and clears the cached inequalities.

If all four shells close, the entry radii by this argument are \(K/\sqrt{1+K^2/4}\). The lower polynomial for one label applies only when its alignment realizes the minimum over all four labels.

## Twenty-two coefficients per pair

Retain the stereographic pair coordinates \(u_i,u_j\) of [the series calculation](../../softplus/SERIES.md) and the Euler comparison \(F-DF(z)z/5\). In place of a prescribed Taylor polynomial with a homogeneous degree-four loss, the verifier accepts an arbitrary invariant quartic in the four Cartesian variables
\[
 x+iy=u_j-u_i,\qquad v+it=u_j+u_i.
\]
Here \(i\) in a complex expression is the imaginary unit. The order of the 22 monomials is
\[
 \begin{split}
 &1,x,\quad x^2,y^2,v^2,t^2,\\
 &x^3,xy^2,xv^2,xt^2,yvt,\\
 &x^4,x^2y^2,y^4,v^4,v^2t^2,t^4,x^2v^2,x^2t^2,y^2v^2,y^2t^2,xyvt .
 \end{split}
\]
Negating the complex sum and conjugating both complex coordinates leave all these monomials invariant. They span the invariant polynomials through degree four. Invariance under the two sign changes requires the exponents of \(y,v,t\) to have the same parity.

Let \(r\) be the reference chord, \(b=2\sqrt{1/r^2-1/4}\), \(a=bx\), \(z_1=by\), \(C+iD=((v+it)^2-(x+iy)^2)/4\), and set
\[
 S=(x^2+y^2+v^2+t^2)/2,\quad H=C^2+D^2,\quad
 m_2=a^2+z_1^2+2C,\quad m_3=2(aC+z_1D).
\]
Then \(G=1+S+H\), \(m=1+2a+m_2+m_3+H\), and the actual chord is \(r\sqrt{m/G}\).
For each row of the exact binary64 [tables](tables), the polynomial \(q\) is checked against
\[
 q\ \le\ \Phi = \sqrt{G/m}\left(1-\tfrac1{10}
  \left[\frac{2S+4H}{G}-\frac{2a+2m_2+3m_3+4H}{m}\right]\right)
\]
on the domain
\[
 S\le(1.00001K/2)^2,\qquad m\ge(.5838/r)^2 G.
\]
The first condition holds because \(S=|u_i|^2+|u_j|^2\) and the second follows from [separation](../../marked/README.md). The logarithmic derivative of \(\sqrt{G/m}\) under uniform scaling gives the displayed formula. At a stationary point the full radial derivative vanishes, hence
\[
 E(X)=\sum_{p=1}^{300}\Phi_p/r_p\ \ge\ \sum_{p=1}^{300}q_p/r_p .
\]
In particular the constant term of the lower polynomial need not equal the reference energy, and its linear term need not be negligible.

### Checking the entire pair domain

[verify.py](verify.py) uses the [same cubic Taylor arithmetic](../cover/remainders.py) already applied to the smaller shells. The [Cartesian evaluator](cartesian.cpp) begins with a rectangular box covering \([-L,L]\times[0,L]\times[0,L]\times[-L,L]\), where \(L=1.415(1.00001K/2)\) with outward slack. This follows from the norm bound and the two sign symmetries. Each center is a binary number. Its half-width is inflated to cover both endpoints. All polynomial products, reciprocals and square roots use the Taylor-model bounds from the original verifier. The direct evaluator avoids division by a fourth power of the radial coordinate.

A box closes if either domain function is strictly negative or the comparison is positive. One or two nonnegative multiples of the domain functions may first be subtracted from the comparison. A failed reciprocal or root test forces subdivision unless a domain test already excludes the box. Choosing a poor multiplier or split can cause failure, never success without both children closing. Failure at the depth or box limit is explicit. The coefficient bounds in the program also keep magnitudes far from binary64 overflow. The basis forms use exactly the Cartesian coordinates above, with no numerical normalization in the proof.

### From the table to a Gram certificate

[gram.Shell](gram.py) sums the constant, linear and quadratic parts in Arb. The factors \(.8\) and \(.3\) in the old matrix checker are undone before calling it. The input array is indexed by the same lexicographic unordered pairs as in the earlier computation. [assemble.cpp](assemble.cpp) constructs the cubic and quartic blocks using the linear forms of the exact chart. For example \(xyvt\) is a product of the symmetric quadratic forms \(xy\) and \(vt\). The largest matrix products have 1,500 summands, within the earlier checked limit of 2,500. All subsequent identity reconstruction and positivity tests are unchanged. The old reference Hessian is used solely to select the scaling of the monomial coordinates.

## Folding by near-symmetries

[symmetry.py](symmetry.py) checks an orthogonal operation \(J\) on site fields consisting of a site permutation and spatial orthogonal matrix. All norms in this section are Euclidean or Frobenius. Write \(Bz\) for the corresponding 25-by-3 ambient tangent field \(T Vz\). The checker verifies
\[
 P^T P\prec8.4 I, \qquad V^T V\succ1.000003 I,\qquad
 \|JP-P\|<6\cdot10^{-12},\qquad \|JB-BD\|_F<5\cdot10^{-9}
\]
for each operation. In the last norm all 47 columns are included. The matrix \(D\) is orthogonal, acts separately on weak and stiff coordinates, and has weak part \(D_w\). The checks use Arb, including the reference permutations, spatial orthonormalization and all matrix comparisons. Proposed matrix entries are either signs, or independent blocks of dimension one and two specified by exact trigonometric values.

| Label | Weak action on coordinates 0 through 6 |
|---|---|
| 0 | signs − − − + − + + |
| 1 | signs − − + − + − − |
| 429 | signs − − + + − + + |
| 6066 | on pairs (0,1), (2,3), (5,6), rotations through \(+120^\circ,-120^\circ,+120^\circ\), respectively, with coordinate 4 fixed. Its inverse is checked separately. |

No symmetry is assumed of a minimizer.

### Transfer to a stationary point in the slice

In the closest chart, \(X\) at \(P\) has tangent field \(Bz\). Permuting sites and applying the orthogonal transformation gives \(JX\) at \(JP\) with field \(JBz\) and zero rotational derivative of the log product. Change the reference back to \(P\). As in [the earlier reflection proof](../shells/README.md), the ambient field is
\[
 H(p,x)=2(I-pp^T)x/(1+p\cdot x).
\]
The total chord norm is below .62 throughout the following adjustment. Indeed it starts below .611, grows by less than \(6\cdot10^{-12}\) for the reference change and by at most \(10^{-10}\) during the rotation. All denominators therefore exceed 1.8. Subtracting the fractions bounds field changes by 3 times the reference displacement or 2 times the point displacement, using \(\|pp^T-qq^T\|\le2\|p-q\|\). At \(JX\) the new field differs from \(JBz\) by at most \(1.8\cdot10^{-11}\).

The rotational gradient norm of the negative log product equals half the norm of the sum of the reference cross products with the field. Its initial value after changing the reference is less than
\((5\cdot1.8\cdot10^{-11}+.611\cdot6\cdot10^{-12})/2<5\cdot10^{-11}\).
The same second derivative comparison as in the earlier reflection proof gives at least \((25-8.4)/2-5(.62)/1.8>6\) along any unit-speed rotation. Consequently the minimum over a rotation ball of angle \(2\cdot10^{-11}\) is interior and restores the slice.

The resulting trial \(X'\) has field \(Bz'\) and satisfies the original energy, stationarity and separation hypotheses. It obeys
\[
 \begin{split}
 \|Bz'-JBz\|&<3\cdot10^{-10},\\
 \|z'-Dz\|&\le\|Bz'-BDz\|<4\cdot10^{-9},\\
 \|z'\|&<K/\sqrt{1.000003}+4\cdot10^{-9}<K.
 \end{split}
\]
A lower bound on squared norm in the shell can thus lose at most \(5\cdot10^{-9}\). For a conditional polynomial with a smaller upper radius, the cover must ensure that upper bound also for the restored trials. A sufficient condition is to allow \(4\cdot10^{-9}\) of additional norm when applying that smaller bound to the original minimizing chart.

### Transfer of the lines

Write \(u_j=(a_j,n_j)\) and \(u_j\cdot z\le b_j\) for the recomputed original lines. The checker verifies \(\|u_j\|<10\). For each reflection the checker also finds, for every \(j\), a row \(i\) satisfying \(\|(D^T u_j,b_j)-(u_i,b_i)\|<10^{-9}\). Cauchy–Schwarz against \((z,-1)\) gives an error below \(2\cdot10^{-9}\) at \(Dz\), and below \(42\cdot10^{-9}\) at \(z'\).

For 6066 the list of aliases need not be closed under rotation. We check the inequalities again by geometry. For each stored row the program verifies a corresponding alias with parameters \(m=\max_i\|\xi_i\|<2\) and \(h=\|(V^T\xi)_{7:}\|>.01\) in [the closest-chart argument](../../wide/README.md). The recomputed normalized row is checked to within \(10^{-9}\) in joint Euclidean norm including its offset. The latter comparison makes any dependence on numerical alignment proposals immaterial.

Let \(\chi_0=\chi(P,X)\). Changing the reference at \(JX\) raises \(\chi\) by at most \((4/1.8)5\cdot6\cdot10^{-12}<7\cdot10^{-11}\), and restoring by minimization cannot increase it further. For any matched reference \(Y\) of label \(k\),
\[
 \chi(P,X')-\chi(Y,X')\le
 (1-\kappa_k^2/\kappa^2)\chi_0+7\cdot10^{-11}.
\]
This follows because the closest-chart minimum is unchanged by the transformation. Also \(\|Bz'\|\le K+3\cdot10^{-10}\). In the line calculation the term
\(m^2 K^2/(4-mK)\) has derivative in \(K\) bounded by 3 for \(m<2, K\le.611\). Thus the relaxed row at \(z'\) loses at most
\[
 (7\cdot10^{-11}+9\cdot10^{-10})/(2h)
   +10^{-9}\sqrt{1+.611^2}<6\cdot10^{-8}.
\]
For \(Dz\) allow another \(10(4\cdot10^{-9})\). Consequently `folded_lines` adds \(1.2\cdot10^{-7}\) to each offset for 6066. It adds \(2\cdot10^{-9}\) for the three reflections. This enlargement must precede any nonnegative combination or renormalization.

### Transfer of the polynomials

For every certificate require \(0\le\mu\le2\) and \(\sum_j\lambda_j<20\), with all \(\lambda_j\ge0\). The shell and line losses at \(z'\) sum to less than \(2(5\cdot10^{-9})+20(6\cdot10^{-8})<1.4\cdot10^{-6}\). If \(p(t)=\sum c_\alpha t^\alpha\) is a lowered polynomial from the matrix verifier, it must therefore satisfy \(p(w'/K)<1.4\cdot10^{-6}\). The gradient norm on the unit ball is bounded by \(L=\sum|c_\alpha||\alpha|\). Before using the polynomial on the folded domain, `reflected` subtracts at least
\[
 1.4\cdot10^{-6}+4\cdot10^{-9} L/K
\]
from its constant. For a smaller normalization radius in the argument of \(p\), use that radius in place of \(K\) in this loss and ensure the corresponding domain. The loss covers the difference between \(w'\) and \(D_w w\). Substitution of signs is exact. For 6066 the two rotations act on the pair comparison only through the final seven-variable polynomial. Each degree-four or lower monomial of that polynomial is substituted using the exact block entries \(-1/2,\pm\sqrt3/2,1\), enclosed in Arb. The sum of the absolute conversion errors of the resulting coefficients on the unit ball is subtracted again from the constant term.

The identity and the weak actions in the table form a group for each label. Their images of the first coordinate sum to zero. One may therefore select a folded vector \(z_f=Dz\) with \((z_f)_0\ge0\). Its weak orbit is precisely the set of transformed weak points just bounded, independently of any multiplication law among the stiff actions. Hence all two or three lowered versions of each polynomial must be negative on the same folded weak point. Its stiff part has the original norm and the folded lines. If the cover bounds the largest one-site displacement on the folded vector, it must add at most \(.611(5\cdot10^{-9})\) to transfer that bound to the original minimizing chart.

## Verification and replay

Run the following on the verification host with the project's pinned verification dependencies and C++20 toolchain. The verifier uses a temporary build directory. It does not import the numerical optimizer.

~~~sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python -B bridge/enlarge/verify.py --jobs 2
~~~

Use `--part pairs` or `--part symmetry` to check just one calculation, and `--label` to check individual labels. The pair tests have the following Worldstream counts. The single-worker wall times exclude the one-time build and symmetry checks. The table files together occupy 211,712 bytes.

| Label | Number of pairs | Cartesian boxes | Seconds |
|---|---:|---:|---:|
| 0 | 300 | 12,247,548 | 35.1 |
| 1 | 300 | 12,430,694 | 35.3 |
| 429 | 300 | 12,367,724 | 34.9 |
| 6066 | 300 | 11,991,228 | 39.8 |
| Total | 1,200 | 49,037,194 | 145.1 |

The following shows how the matrix and cover stages consume these checks. Here `certificates` are proposals in the format of `wide.check.Shell.prove` and `work` is an existing, writable build directory.

~~~python
from bridge.enlarge import gram, symmetry, verify

gram.windows(610)
shell = gram.Shell(label, gram.library(work), verify.table(label))
polys = []
for cert in certificates:
    symmetry.check_weights(*cert[2:])
    polys.append(shell.prove(*cert))
copies = symmetry.reflected(polys, symmetry.certify(label))
lines = symmetry.folded_lines(label)
~~~

The returned copies are already lowered, with the original block followed by one or two transformed blocks. The combined list of offsets in `lines` still has to be rounded outward for the floating-point cover. Each matrix must be verified with the same window and line list as used for its domain argument. If a smaller window is used, the per-pair comparison remains true. Clear the cached lines with `gram.windows` and recompute the alias, symmetry, matrix and cover tests. The table filenames always use 610 for this set of four labels.

## How the tables were found

The search uses the fact that the local branch already excludes a neighborhood of the origin. A lower polynomial can spend a small constant deficit at zero to be much more accurate near the actual displacements. In one variable this can be seen by majorizing \(t^6\) on \([-a,a]\) with
\[
 t^6 + (a^2-t^2)(t^2-b^2)^2.
\]
The degree-six terms cancel. The quartic touches the target at both signs of \(b\) and at both endpoints. In four variables the analogous optimization uses the 22 coefficients above. They are fitted directly in a linear program without requiring any lower-order coefficient to be the Taylor coefficient.

[learn.py](learn.py) first solves per-pair linear programs on low numerical energy states, perturbations and random domain samples. Even with good agreement there, a quartic can significantly underestimate the energy in directions that twist a single short edge. [game.py](game.py) searches for those motions by descending the current whole polynomial with domain penalties. It adds bad points to the distribution used to price the short-pair objectives, keeps the old constraints and solves them again with warm starts. The trial polynomial is a running average. [refit.py](refit.py) adds local cuts at threatened pair constraints. Finally [secure.py](secure.py) reads actual failed boxes from the verifier and tries a further adjustment by a nonnegative multiple of \((.003+S)^2\). Each adjustment is checked anew. No approximation in these searches, including any sample minimum, is assumed in the proof.

To recreate only the numerical Gram-search inputs, `python -B bridge/enlarge/sdp.py --prepare` writes `work/enlarge/safeLABEL_610.npy` for all four labels. These files use the scaled loss relative to the old Taylor polynomial and are strictly for numerical discovery. The exact table in `tables` is the input to the verifier. For a fresh numerical search of the pair tables use `python -B bridge/enlarge/train.py 0 1 429 6066` with an empty `work/enlarge` directory. The search uses NumPy and SciPy, including SciPy's bundled HiGHS interface. It resumes existing exploratory files and can produce different proposals across systems. Discovery uses a slightly larger ball to train the LP, followed by verification on the displayed windows. The published direct tables avoid all these search dependencies.
