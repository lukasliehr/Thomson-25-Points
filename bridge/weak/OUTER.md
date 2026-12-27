# Reusing the nearest chart on a second radial interval

The [first direct proof](README.md) contains a useful conditional
conclusion stronger than its uniform chord entry test. Its proof
works at any chart minimizing \(\chi_l/\kappa_l^2\) for which the
minimum is at most 1, provided the selected chart norm is in the
verified interval with room for restoration. In particular the
uniform chord bound is only one way to enter the test.

Use the **same** four logarithmic normalizations throughout, with
\(K=.610,.610,.584,.584\), and the same [direct pair
polynomials](../enlarge/README.md), alias list and coordinate basis.
Assume a different minimizing orbit. If the selected label is 0
or 1, the [eight shells](../cover/README.md) give
\(\|z\|>.475\) by the stereographic Lipschitz bound and the
verified norm of the basis. If the label is 429 or 6066 they give
\(\|z\|>.456\). All original lines hold because \(\chi_l\le\kappa_l^2\).
The restoring error at a copy is less than \(4\cdot10^{-9}\).
Thus for labels 0 and 1, if \(\|z\|\le .549\) the upper endpoint .550
of the earlier matrix interval holds also after restoration. The
lower-end loss and all line errors have already been charged. The
earlier folded cover gives a contradiction. For the other labels use
.526 and .527 in the same argument. This is the reason one may start
the second comparison at .549 and .526 even though these numbers
exceed the preceding **uniform chord** radii.

Use the new upper windows \(R_l=.590,.590,.565,.565\). The formula
for \(C\) in the [first proof](README.md) with these \(R_l\) imposes
the upper endpoints with more than enough room for restoring the
copies. All four matrix tests and their weak-coordinate covers
passed. The chord radii and projection cutoffs in the table follow
from [outer.py](outer.py).

| Label | Chart norm tested | Chord radius rounded down | Squared projection cutoff |
|---|---|---:|---:|
| 0 | .549 to .590 | .56588 | .30947 |
| 1 | .549 to .590 | .56588 | .30949 |
| 429 | .526 to .565 | .54363 | .28587 |
| 6066 | .526 to .565 | .54363 | .28656 |

These are separate sufficient conditions. The polar conversion uses
the unrounded Arb entry radii. The interval calculations are at the
end of the [record of the first shell and polar tests](../evidence/smallreplay_guarded.log).

| Replay | Gram certificates | Folded boxes visited | Unresolved |
|---|---:|---:|---:|
| [Candidate](../evidence/checknear0.log) | 140 | 16,657,192 | 0 |
| [9050](../evidence/checknear1.log) | 154 | 17,907,526 | 0 |
| [429](../evidence/checknear429.log) | 61 | 8,892,530 | 0 |
| [6066](../evidence/checknear6066.log) | 41 | 16,657,440 | 0 |

After both commands in [the first proof](README.md), run the following
on the proof host.

~~~sh
python -B bridge/weak/outer.py --jobs 8
~~~

The four single-label runs followed by `--bounds` check the same
implications. The latter option checks only the polar comparisons.
The [sharded reader](../shards.py) concatenates successive pieces of
an archive, then the original matrix decoder and directed tests run.

## Converting proposals for different radii

One can cheaply improve a multiplier when shrinking its ball. In the
Gram identity write the nonnegative contribution as
\[
     (1-\|z\|^2/R^2)\,y^T G y,\qquad y_i=z_i/\sigma_i.
\]
If \(0<r<R\), set \(G'=(r/R)^2G\). Then
\[
 (1-\|z\|^2/R^2)y^T G y
   =(1-\|z\|^2/r^2)y^T G' y+
    (1-r^2/R^2)y^T G y.
\]
The last form is positive semidefinite. Add it on the linear
monomials of the Gram proposal and reduce the free weak block by
taking the Schur complement of the remaining block. The scalar
upper-ball multiplier also improves the constant by
\(\nu(R^2-r^2)\). The [search program](reuse.py) uses these steps,
then keeps a small set of proposals and searches for further ones
on weak boxes where they fail. No assertion about a larger ball
is used in verifying the new proposals at radius \(r\).
