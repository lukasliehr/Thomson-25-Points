# An upper bound for chords on a common face

Run `python marked/edge_bound.py` from the project directory. This is a separate calculation using [the marked-pair separation bound](README.md) and [the covering bound](../fan/cover.py). In any stationary configuration satisfying the hypotheses of the marked-pair result, **every chord whose endpoints lie on the same supporting plane has length below 1.175**. This includes all edges and every possible diagonal in a face. Its endpoints have inner product greater than 0.3096875.

## Additional shift

Keep the notation for \(X,Y,d,t,L,C,R\) from [README.md](README.md). Suppose \(X,Y\) both lie on the supporting plane of unit outward normal \(n\), so

\[
 n\cdot X=n\cdot Y=\eta,\qquad n\cdot z\le\eta\quad\text{for all other points }z.
\]

The covering bound gives \(\eta>0.795\), and Cauchy–Schwarz gives
\(\eta\le |X+Y|/2=\sqrt{1-d^2/4}\). Thus \(d<1.214\).

For a band \(d_0\le d\le d_1\), let \(H\) be an upper bound for \(\sqrt{1-d_0^2/4}\).
Choose a polynomial \(g>0\) on \([-1,H]\) and write

\[
 (\eta-x)g(x)=\sum_{\ell\ge0}e_\ell(\eta)P_\ell(x).
\]

Replace each vector \(q_\ell\) in the completion of squares by
\(q_\ell+e_\ell(\eta)\Phi_\ell(n)\) for \(\ell>0\). Here \(q_\ell=0\) in any degree without an original shift. All relevant \(h_\ell\) are positive. Each linear term gains at least \(-e_0(\eta)\), because

\[
 \sum_{\ell>0} e_\ell(\eta)P_\ell(n\cdot z)
     =(\eta-n\cdot z)g(n\cdot z)-e_0(\eta).
\]

The square-completion cost gains a cross term as well as a square. Thus we can **add** the following quantity to the right side of the lower bound on \(E-U\),

\[
 K(t,\eta)=-23e_0(\eta)-
 \sum_{\ell>0}\frac{e_\ell(\eta)}{h_\ell}
 \left(\frac{e_\ell(\eta)}2+L_\ell(n)\right),\qquad
 L_\ell(n)=q_\ell\cdot\Phi_\ell(n).
\]

The addition identity \(\|\Phi_\ell(n)\|^2=1\) gives the coefficient of the square term.
The function \(L_\ell(n)\) is the degree-\(\ell\) contribution to the linear term in the original checker, evaluated at \(A=\eta,B=0\). This makes \(K\) a polynomial.

## Verification

The Legendre coefficients of \(g\) are the integers `g` in `edge_bound.json` divided by \(2^{40}\). The other fields use the [marked-pair encoding](README.md). The recurrence for \(xP_j(x)\) gives the affine coefficients \(e_\ell(\eta)\). In `check_slab` the polynomial variable \(r\) temporarily plays the role of \(\eta\). Convert \(K\) exactly to tensor Bernstein coefficients on

\[
 0.795\le\eta\le H,\qquad 1-d_1^2/2\le t\le1-d_0^2/2 .
\]

For each Bernstein index of \(t\), take the smallest coefficient over the indices of \(\eta\). This yields a polynomial \(k(t)\le K(t,\eta)\) by nonnegativity and partition of unity. In the marked-pair residual take \(w_0=1/d_0\) and allow \(c\ge-1/2\), so \(1+c(1+t)\ge0\) still holds. Check

\[
 r^3s^3(R+k(t))>0\quad\text{on}\quad
 [0.5838,2]^2\times[1-d_1^2/2,1-d_0^2/2].
\]

Averaging over the 23 other points forces \(E>U\), excluding the band. The six closed bands cover \([1.175,1.214]\).
