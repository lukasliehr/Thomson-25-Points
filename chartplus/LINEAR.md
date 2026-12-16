# A single affine statistic for a whole stopping region

Assume stationarity and \(E(X)\le E(P_0)\), as in [the stereographic theorem](README.md). For a real matrix \(M\) with three independent columns write \(H_M=M(M^TM)^{-1}M^T\). For any matching consider
\[
 L_S(X)=\operatorname{tr}(X^TSX)
       =\operatorname{tr}S + 2\sum_{i<j} S_{ij}\,x_i\cdot x_j .
\]
This is one affine statistic on unordered dots. Each of the following five tests is independent of the hull and of the inertia estimate.

* For any of the four individual references \(P\), set \(S=I-H_P\). The sufficient upper bounds on \(L_S\), in order of labels \(0,1,429,6066\), are **.0048, .0052, .009, .0105**. The conclusion is the corresponding row of the stereographic theorem.
* Take \(P\) and \(Q\) to be the candidate and 9050 reference with the fixed orthogonal alignment of `midpoint` in [linear.py](linear.py). Set
\[
 M=(P+Q)/2,\quad D=(Q-P)/2,\quad J=I-H_M,
 \qquad S=J-.99H_{JD}.
\]
Then **\(L_S(X)\le.00033\) implies the candidate orbit**. The statistic uses the same coefficients at both ends. In fact each endpoint scores below .000103 and the test passes on an entire radius-.008 neighborhood of the segment in ambient tuple distance.

Run `python -B chartplus/linear.py` after `chartplus/check.py`. The function `price(label)` gives the constant and the 300 coefficients as Arb intervals in lexicographic order, with `"segment"` for the joint test. The function `accepts(dots,label,perm)` uses Arb intervals indexed by sorted unordered pairs, with `perm` going from reference to input. In graph price bounds this statistic can be included as an ordinary pairwise penalty. For example, on a branch outside the test, \(E\ge (E-\beta L_S)+\beta L_{\rm cutoff}\) for \(\beta\ge0\). The tests do not themselves show which branches meet the cutoffs.

## A preliminary bound using just row norms

Use \(M=P,\ D=0\) in the individual case. In the joint case the fixed rotation has columns \(a,c\times a,c\), with \(a\) the normalized first integer vector and \(c\) the normalized cross product of \(a\) with the second. Its proximity to optimality plays no role. Write \(J=I-H_M\) and \(Z=JX\). If the chosen test holds, \(\|Z\|_F^2\le s\), where \(s\) is the stated threshold individually, or .033 jointly since \(S\succeq.01 J\). Also
\[
 \|m_i\|^2=1-\|D_i\|^2,\qquad
 \left(\sum_i\|D_i\|^4\right)^{1/2}\le\epsilon
\]
with \(\epsilon=0\) individually and .0025 jointly.

Write \(X=MA+Z\). For \(C=AA^T-I\),
\[
 m_i^T C m_i=-2x_i\cdot Z_i+\|Z_i\|^2+\|D_i\|^2 .
\]
On symmetric \(3\times3\) matrices the linear map \(C\mapsto(m_i^TCm_i)_i\) has least singular value above 1.79 in Frobenius coordinates, checked by six-dimensional positive definiteness. Thus
\[
 \|C\|_F\le h=\frac{(2+\sqrt s)\sqrt s+\epsilon}{1.79}<1.
\]
Use the orthogonal polar factor of \(A\) and \(\|M\|_{\rm op}^2<8.4\). The squared distance to \(M\) under optimal alignment is at most
\[
 b=s+8.4\left(\frac{h}{1+\sqrt{1-h}}\right)^2.
\]
Indeed the singular values of \(A\) are the square roots of the eigenvalues of \(I+C\), and the two residuals in the decomposition of \(X\) are orthogonal. This step uses no stationarity or energy information.

## Using the row equations again

After the optimal alignment write \(Y=X-M,\ x=\|Y\|_F^2\). The alignment implies \(\sum_i m_i\times Y_i=0\). For \(r=\|D\|_F>0\) put \(u=\langle D,Y\rangle_F/r\), and otherwise put \(u=0\). The routine `lifted` builds a quadratic form in the 75 entries of \(Y\). The positive matrix tests establish
\[
 L_S(X)+k\sum_i(m_i\cdot Y_i)^2+h' u^2\ \ge\ c x .
\]
Here \(SM=0\), and the added square of the infinitesimal rotation sum vanishes. The exact row equation \(2 m_i\cdot Y_i=\|D_i\|^2-\|Y_i\|^2\) now gives
\[
 L_S(X)\ \ge\ c x-h' u^2-\frac{k}{4}\left(x^2+\sum_i\|D_i\|^4\right). \tag{1}
\]

For each individual test take \(k=5,\ c=.335,\ h'=0\). Between the squared radius of its unconditional ball and \(b\), the concave lower bound in (1) exceeds the chosen cutoff at both ends. Hence \(X\) is in the ball.

For the segment, the squared distance to the nearer endpoint in this alignment is \(x+r^2-2r|u|\). If neither endpoint ball applies, then \(x>x_0=.124^2-r^2>0\) and \(2r|u|<x-x_0\). The verification uses the following three enclosures.

| Interval for \(x\) | \(k\) | \(c\) | \(h'\) | Upper bound on \(u^2\) |
|---|---:|---:|---:|---|
| \([x_0,.02]\) | 5 | .073 | .0633 | \((x-x_0)^2/(4r^2)\) |
| \([.02,.04]\) | .4 | .029 | .0193 | \((x-x_0)^2/(4r^2)\) |
| \([.04,b]\) | .1 | .013 | .0032 | \(x\) |

All three right sides of (1) after substitution are concave in \(x\) and exceed .00033 at both endpoints. This proves entry into a ball.

Finally \(0\preceq S\preceq I\) and \(L_S(M+tD)=.01t^2\|JD\|_F^2\) for \(|t|\le1\). Adding a perturbation of norm at most .008 raises \(\|S^{1/2}X\|_F\) by at most .008, and \(.1r+.008<\sqrt{.00033}\). No realization of every interpolated tuple by unit rows is needed.
