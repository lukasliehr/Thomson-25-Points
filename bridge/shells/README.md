# Sign reflection and stronger quartics for the outer shells

These two reductions apply to labels 0 and 1 and the shell
\(.420\le\|z\|\le .490\) in [the seven-coordinate argument](../../wide/README.md).
They preserve its hypotheses. A complete cover and the earlier energy, separation,
chart, remainder and matrix checks are still needed to infer an entry radius.

## Reflect every quartic

Keep the minimizing alignment of the wide proof and its coordinates \(z=(w,s)\).
Let \(D\) be a diagonal matrix of 47 signs. The first seven, denoted by \(D_w\),
are as follows.

| Label | Signs in the order of the weak coordinates |
|:--|:--|
| 0 | − − − + − + + |
| 1 | − − + − + − − |

Write \(Bz\) for the ambient tangent field with rows \(T_i(Vz)_i\) in the
notation of [the gauge construction](../../softplus/README.md).
Let \(J\) permute the sites and right-multiply the three-dimensional vectors
by an orthogonal matrix. [symmetry.py](symmetry.py) uses the permutation of the
earlier two-coordinate proof and an orthonormalization of a numerical alignment.
For both labels, `certify` checks with Arb that
\[
 \begin{split}
 P^TP&\prec 8.4 I, \qquad V^TV\succ1.000003 I,\\
 \|JP-P\|_F&<6\cdot 10^{-12},\qquad
 \|JB-BD\|_F<3.1\cdot 10^{-9}.
 \end{split}
\]
The last norm includes all 47 columns. There is no assumption of symmetry
on the trial configuration.

### Restoring the rotation slice

The trial \(JX\) at the reference \(JP\) has tangent field \(JBz\).
Its rotational derivative of the negative log product vanishes. Change the
reference to \(P\) with the trial fixed. On the whole calculation below
the Frobenius distance from the reference stays below .5, so
\(1+p_i\cdot x_i>1.875\).
For the ambient stereographic field
\[
 H(p,x)=2(I-pp^T)x/(1+p\cdot x)
\]
the difference bounds are 3 times the reference displacement and 2 times
the point displacement. These follow by subtracting the fractions,
using \(\|pp^T-qq^T\|\le 2\|p-q\|\) and the displayed denominator bound.
The change so far in the field is below \(1.8\cdot10^{-11}\).
The rotational gradient norm of
\(-\sum_i\log((1+p_i\cdot x_i)/2)\) equals
\(\frac12\|\sum_i p_i\times H(p_i,x_i)\|\).
Its new norm is less than
\((5\cdot1.8\cdot10^{-11}+.49\cdot6\cdot10^{-12})/2<5\cdot10^{-11}\).

Allow a further rotation of angle at most \(2\cdot10^{-11}\).
It moves the tuple by at most \(10^{-10}\). All stated distances are
indeed below .5 since \(\|X-P\|_F\le\|Vz\|\le.49\).
Along every unit-speed rotation with axis \(v\) the second derivative of the
negative log product is bounded below by
\[
 \sum_i\frac{p_i\cdot x_i-(p_i\cdot v)(x_i\cdot v)}{1+p_i\cdot x_i}
 \ge (25-8.4)/2-5(.5)/1.875>6.
\]
Here the square of the first logarithmic derivative is nonnegative, and
the numerator differs from \(1-(p_i\cdot v)^2\) by at most
\(\|x_i-p_i\|\). Every radial derivative therefore points outward on the
boundary of the rotation ball. A minimum inside restores the slice.

The restored trial is stationary for the energy, has the same energy and
pair separation, and has tangent field \(Bz'\) for some \(z'\). Consequently
\[
 \|z'-Dz\| \le \|Bz'-BDz\|_F
 <1.8\cdot10^{-11}+2\cdot10^{-10}+.49(3.1\cdot10^{-9})<2\cdot10^{-9}.
\]
In particular \(\|z'\|<.49/\sqrt{1.000003}+2\cdot10^{-9}<.49\).
The pairwise remainders for the entire ball still apply. The lower shell
condition can lose at most \(2\cdot10^{-9}\) in squared norm because
\(\|z'\|+\|z\|<1\).

### Transfer of the other-match inequalities

Write each line as \(u_j\cdot z\le b_j\), including all 47 components of
the normal. For each \(j\), the checker finds a line \(i\) in the same list with
\[
 \|(D u_j,b_j)-(u_i,b_i)\|<10^{-9},\qquad \|u_j\|<8.
\]
It follows from Cauchy–Schwarz against \((z,-1)\) that
\(u_j\cdot Dz-b_j<2\cdot10^{-9}\). At \(z'\) the error is below
\(18\cdot10^{-9}\). The new orientation need not be a global minimum
of the alignment objective.

For each verified quartic certificate `check_weights` requires
\(0\le\mu\le1\) and \(\sum_j\lambda_j<5\). In the wide comparison
the shell and line multipliers cost at most
\(2\cdot10^{-9}+5(18\cdot10^{-9})<1.1\cdot10^{-7}\) at \(z'\).
The positive remainder from the outer radius still has its original sign.
Thus the lowered binary polynomial \(q\) returned by `Shell.prove` satisfies
\(q(w'/.49)<1.1\cdot10^{-7}\). On the unit ball a Lipschitz bound is
\(L_q=\sum_\alpha |q_\alpha||\alpha|\), by differentiating each monomial.
The transfer gives
\[
 q(D_w w/.49)
 < 1.1\cdot10^{-7} + (2\cdot10^{-9}/.49) L_q.
\]
The function `reflected` rounds the right-hand side upward and subtracts
at least that amount, and at least \(3\cdot10^{-6}\), from the constant term.

Take \(z_f\) equal to \(z\) or \(Dz\) to ensure \((z_f)_0\ge 0\).
Both sets of diminished polynomials must be negative at \((z_f)_w/.49\).
The original lines, with \(2\cdot10^{-9}\) added to each offset, hold
there as well. This is the reason for using `folded_lines` before combining
or normalizing the rows. The cover may restrict its first coordinate to
the positive half of the unit ball.

## Stronger polynomials from the same Gram matrix

[schur.py](schur.py) generates **proposals**. Every result goes through
the unchanged [Gram matrix verifier](../../wide/check.py), including its
polynomial identity reconstruction, coefficient loss and strictly positive
matrix checks. No floating-point optimization is a premise of the proof.

In scaled variables let \(t_i=2w_i/\sigma_i\), \(x_j=s_j/\sigma_{7+j}\)
with indices starting at zero. The 1,176 monomials in the verified matrix
can be reordered as
\[
 W(t)\in\mathbb R^{36},\qquad
 Y=B(t)x=(1,t_0,\ldots,t_6)^T\otimes x\in\mathbb R^{320},\qquad
 h(x)\in\mathbb R^{820}.
\]
Here \(W\) contains all purely weak terms and \(h\) contains the purely
stiff quadratics. Subtract a small strictness margin from the matrix and
take its Schur complement over \(h\). The remaining part reads
\[
 W^TAW+2Y^TRW+Y^THY.
\]
One can change nonnegative line multipliers by adjusting the constant
column of \(R\) in the first 40 rows and the weak polynomial. The search
uses coordinate ascent at a prescribed \(t_0\).

A replacement \(R\mapsto Z\) with
\[
 B(t)^T ZW(t)=B(t)^T RW(t)
\]
preserves all mixed terms at every point. Completing the square in \(Y\)
allows the free polynomial to gain
\(W^T(A-Z^TH^{-1}Z)W\). At one prescribed \(t\) the best choice of
\(ZW(t)\) with the required image under \(B(t)^T\) is
\[
 H B(t)\big(B(t)^T H B(t)\big)^{-1}B(t)^T R W(t).
\]
We match the value and first derivatives of this expression at the target.
The remaining quadratic coefficients of \(ZW(t)\) minimize the sum of their
squared \(H^{-1}\) norms subject to the 28 quadratic and 84 cubic coefficient
identities, each in 40 components. This gives a linear system of order 4,480.
The resulting quartic is valid on the entire ball if its Gram check succeeds,
even though the target was only a single point. This construction needs
no additional remainder bounds.

### Mixtures, moment corrections and a smaller radius

[witnesses.py](witnesses.py) gives short recipes for blending several
input certificates before the Schur complement. Convex mixing can help
because the minimizers over the relaxed variables \(h\) of two different
forms need not coincide. The recipes also exploit two changes to a proposal.

* If \(D\) is a positive semidefinite matrix of order 40, add
  \(x^TDx-\langle D,xx^T\rangle\), represented once on the block
  \(x\times x\) and once as a constant times \(h\). The two terms cancel
  on true monomials. They need not cancel when \(h\) is relaxed. At a fixed
  weak point, `moments` takes projected gradient steps on \(D\) to raise
  the minimum of the form over independent \(x,h\). The gradient is the
  discrepancy between \(xx^T\) and the symmetric matrix represented by
  the minimizing \(h\), with off-diagonal entries halved.
* A nonnegative rank-one addition to the weak block of the ball multiplier
  supplies a chosen scalar multiple of the ball constraint at the target.
  Its mixed quartic terms can all be placed on the \(ws\times ws\) block.
  No new type of multiplier is needed.

For a verified upper bound \(\|z\|\le R_*\le .490\), `capped` sets
\(d_i\) to a rounded-down value of \(\sigma_i^2/R_*^2\) in the matrix
identity. This makes \(1-\sum_i d_i y_i^2\ge0\), as required in the
wide proof. The output polynomial remains in the variables \(w/.490\).
The proposal initially multiplies the old ball matrix by
\((R_*/.490)^2\), leaving its quartic contribution almost unchanged
and releasing some quadratic energy. Only the reassembled, checked matrix
is used.

**Domain restriction.** The extra polynomials with cap 487 are conditional
on the cap in every chart being used. For the folded and reflected
polynomials it suffices to prove \(\|z\|\le.487-2\cdot10^{-9}\) in the
original minimizing chart, by the bound on \(z'-Dz\) above. Equivalently one
may establish the cap separately at both orientations. The cap 490
polynomials require no extra restriction.

## Reproduction and scope

With the packages of the main repository and one BLAS thread, run

~~~sh
python -B bridge/shells/symmetry.py
python -B bridge/shells/witnesses.py --work /tmp/thomson-shells --cap 490 --cap 487
python -B bridge/shells/schur.py --test /tmp/thomson-shells/certify.so
~~~

Use a fresh scratch path. The second command checks the fixed mixtures and
prints values of the lowered quartics at the targets. The third checks the
additional unmixed certificates. The second command's
scratch pickle files are for exploratory covers only. A proof run regenerates
the proposals and verifies them in memory. In particular the target values by
themselves provide no cover.
