# Completing the two outer shells

The [eight-shell comparison](../../wide/README.md) now passes on all four references. The result uses the previous local theorem, the stated separation and inertia bounds, and the hypotheses of that comparison. For a global minimizer, entry into **any one** of the following neighborhoods forces the candidate orbit. Any matching and orthogonal alignment may be used. The chord norm is the joint norm of all 25 displacements. The projection bounds are on squared norms.

| Reference | Joint chord radius rounded down | Sufficient upper bound on \(\|J_P X\|_F^2\) |
|---|---:|---:|
| Candidate | .47592 | .21870 |
| 9050 | .47592 | .21870 |
| 429 | .45661 | .20045 |
| 6066 | .45661 | .20104 |

## Verification

Run the following on the verification host from the project root, after the mathematical prerequisites of [wide](../../wide/README.md). The working directory for temporary builds is created automatically. The three part options are disjoint and together perform every shell check. [entry.py](../../wide/entry.py) verifies the polar conversions. The default does all parts and the conversions in one invocation.

~~~sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python -B bridge/cover/check.py --jobs 12
~~~

For separate runs use the following commands.

~~~sh
python -B bridge/cover/check.py --part remainders --jobs 10
python -B bridge/cover/check.py --part six --jobs 3
python -B bridge/cover/check.py --part outer --jobs 3
python -B wide/entry.py
~~~

The two difficult shells use 58 verified matrices instead of checking all 128 original proposals. Of these, 32 are unchanged, 25 are derived from existing proposals, and one uses a second bound on seven pairs. Selection is fixed. The derivations need some additional old matrices as inputs. Neither those inputs nor the numerical solves need to be accurate, as every output is subjected to the [full matrix identity and positivity test](../../wide/certify.cpp).

| Label | Direct | Derived at .490 | Derived at .487 | New matrix | Weak boxes visited | Open |
|---|---:|---:|---:|---:|---:|---:|
| 0 | 17 | 12 | 0 | 1 | 3,355,062 | 0 |
| 1 | 15 | 8 | 5 | 0 | 2,481,804 | 0 |

The other six shells use the original 63 matrix checks and their original box test. The complete comparison uses 2,407 four-variable remainder proofs. [remainders.py](remainders.py) expands the length-35 polynomial convolution of [remainder.cpp](../../wide/remainder.cpp) at build time. It enumerates the same exponent vectors, retains the same terms with total degree at most three, and sums each component in the original order. It also writes out the four absolute sums by degree. The enclosure formulas, domain tests, rounding allowances and subdivision are unchanged.

To make reduced replacements for the two largest source archives, use a fresh path. [pack.py](pack.py) copies the original byte planes for just the indices needed directly or by a recipe. It compares all decoded entries, including the multipliers. Keep the two reduced files together in a separate directory and use the explicit option to read them.

~~~sh
python -B bridge/cover/pack.py /tmp/n25-packed
python -B bridge/cover/check.py --part outer --packed /tmp/n25-packed --jobs 3
~~~

## Why the polynomial comparisons suffice

Apply Sections 1–4 of the [wide argument](../../wide/README.md) without changing the selection of the closest chart. Write \(z=(w,s)\), with seven weak and forty other coordinates. On either outer shell considered here \(.420\le\|z\|\le K=.490\). A counterexample makes each certified quartic negative. We use both signs of the near-reflection, with the explicit loss and restoring rotation proved in [the reflection and Schur argument](../shells/README.md). Thus it is enough to consider the folded half-ball \(w_0\ge0\). Here and below a folded vector means either \(z\) or its signed image \(Dz\). The proof never assumes a symmetry of the minimizer.

The fixed [Schur recipes](../shells/schur.py) and [mixtures](../shells/witnesses.py) retain more of the contribution of the forty stiff coordinates. A positive Gram matrix gives a lower bound even when the quadratic monomials in the stiff coordinates are minimized as independent variables. Restoring selected relations between those monomials strengthens the bound. Concretely, the recipes change a proposed matrix by terms representing zero on actual monomials, and adjust the free block in the seven weak variables. Their only logical use is to supply input to the original verifier.

### A second comparison at the candidate

The old fourth-order comparison can lose much of its margin in directions that pull the ends of a few short chords apart. On a numerical search of its constrained polynomial, a direction near \(w=(.1905,.1841,-.1371,.2982,-.0527,.1411,.0053)\) exhibited this behavior. We refitted the per-pair upper bounds on the Taylor loss with displacement samples concentrated near that direction. Only seven pairs were changed. The relevant indices in the lexicographic list of unordered pairs are 7, 24, 29, 37, 129, 171 and 172, starting from zero.

[seven.txt](seven.txt) stores each index and twelve exact binary64 parameters in hexadecimal. The four-variable proof applies anew on the **whole original pair domain** to each changed pair. This gives another valid comparison polynomial with the same cubic and a different quartic. [direction.xz](direction.xz) is one matrix proposal in the original format for this polynomial. The old and new inequalities both apply. In particular no sign comparison between the two quartic majorants is needed. The numerical search and its sample direction play no role in the certificate.

### An extra norm bound at 9050

Some boxes admit a sharper norm bound even with the original chart selection. Write \(a_i=\|\tau_i\|^2\) for the displacement at site \(i\) in the original minimizing chart, \(A=\sum a_i\), \(m=\max a_i\). Exponentiate the upper bound on the logarithmic objective and keep the first two nonconstant terms of the product. This yields
\[
 A+\tfrac14\sum_{i<j}a_i a_j\le K^2.
\]
If every row has norm at most .405, then \(\|z\|<.48699999\). Indeed let \(A_0=.48699999^2\) and \(M=.405^2\). If \(A\ge A_0\) and \(m\le A/2\), the pair sum is at least \(A^2/4\) since \(\sum a_i^2\le m A\). Otherwise it is at least \(m(A-m)\ge M(A_0-M)\) by monotonicity on the decreasing half of the parabola. In both cases the displayed left side exceeds \(K^2\), by the Arb comparisons in [check.py](check.py). Also \(\|z\|^2\le A\). The reflected, restored displacement has norm less than .487 by the \(2\cdot10^{-9}\) error estimate. This proves the domain condition for the five additional polynomials.

To check the premise on a weak box, use \(t=w/K\) in the folded coordinates, with center \(c\) and half-widths \(h\). For each site write the two rows of \(V\) as \([W_i,S_i]\). The folded field is bounded at this site by
\[
 K\left(\|\,|W_i c|+|W_i|h\,\|_2+
       \|S_i\|_{\rm op}\sqrt{1-\sum_j (|c_j|-h_j)_+^2}\right).
\]
The two-by-two matrix residual test verifies the upper bound on the operator norm. The sum of the conversion errors in the two rows of \(W_i\) is below \(10^{-12}\). If a reflection was used, the original field differs, up to permutation and isometry, by less than \(K(3.1\cdot10^{-9})\) in joint norm. The program requires the bound to be at most \(.405-10^{-6}\) at every site. This guard covers the conversion, the signed transformation and the numerical evaluation. On a box which fails this test only the unconditional quartics are used.

## Cover by affine lower bounds

[cover.cpp](cover.cpp) begins with a dyadic partition of \([0,1]\times[-1,1]^6\) and discards boxes disjoint from the unit ball or ruled out by the lines of the folded chart. The divisor in \(b/K\) is rounded down after checking positive offsets. A surviving point must have
\[
 \|t\|^2\le1,\qquad a\cdot t-b/K\le\sqrt{1-\|t\|^2}.
\]
For any \(u\ge0\), this implies
\(\|t\|^2-1+2u(a\cdot t-b/K)-u^2\le0\).
Its tangent at any point is a necessary affine inequality. We choose the closest point of the box to \(-ua\) and try to improve \(u\) a few times. Any choice in \([0,1]\) is valid.

Each quartic yields another affine lower bound on the box. Write \(t=c+h\odot x\), \(|x_i|\le1\). Expand at the center. Retain the constant and linear terms. For a pure quadratic \(d x_i^2\) use the lower bound \(d\) if \(d<0\). Otherwise use its tangent at any \(v\in[-1,1]\), adding \(2dv x_i-dv^2\). Subtract absolute bounds for the mixed quadratic terms and all cubic terms. For the fourth derivative tensor \(F\), symmetry and \(2h_i h_j h_k h_l\le h_i^2h_j^2+h_k^2h_l^2\) bound the fourth-order loss by
\[
 \tfrac1{24}\sum_{ij} h_i^2h_j^2\sum_{kl}|F_{ijkl}|.
\]

For a counterexample every resulting affine function must be nonpositive. If a function \(p+g\cdot x\) has \(p>\sum|g_i|\), the box is finished. We also try convex combinations of two functions. It suffices to try the endpoints and weights at which one gradient component changes sign, since the lower bound is piecewise linear in the weight. Testing fewer functions can only leave more work. This combination test finished 631,352 candidate boxes and 449,786 saddle boxes. All other nonterminal boxes split into two closed children. A skipped task or a bottom-level failure cannot yield success.

### Numerical guard

The cover uses nearest binary64 arithmetic with implicit contraction and fast math disabled. It verifies finiteness through magnitude checks on all coefficients, a sum of absolute derivative tensor entries below \(10^4\) per polynomial, and plane entries below 16 in absolute value. Widths at termination in the main replay are below .00008. The coordinates and endpoints are dyadic and each bisection splits a component of width at least half the largest. Thus the squared distances used for domain rejection are exact sums of dyadics with fewer than 53 significant bits. A negative radicand after a failed exterior test is clipped to zero.

For the affine tests the absolute rounding guard is \(2\cdot10^{-8}\). To see the scale, view the clamped tangent points and interpolation weights as the actual binary choices, with no accuracy assumption. The latter are used only inside \((0,1)\). For a Taylor term, the absolute contribution of all translations, rescalings and subdivision of a monomial of degree \(d\) between the constant, linear and higher terms is bounded by the corresponding absolute derivative tensor entry times \(2^d/d!\). The quadratic tangent can increase this bound by a factor of three. Thus \(10^5\) bounds the integrated sum of absolute contributions, also after convex mixing. Each summand goes through fewer than 500 roundings along its path, including the 49-entry fourth-order row sum, the tensor contractions, and the final affine comparisons. The relative product error is below \(500\cdot 2^{-53}/(1-500\cdot 2^{-53})\), giving absolute error below \(6\cdot10^{-9}\). The line computations use smaller sums, and choosing a slope through division does not require the division to be accurate. The separate row test has its larger guard above. Binary64 underflow in additions and products contributes less than \(10^{-280}\) even summed over a box. As in the original proof, the numerical assumptions and analytic estimates are part of the CAP.
