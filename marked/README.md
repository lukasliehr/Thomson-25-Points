# Marked pairs for the 25-point Thomson problem

Run `python marked/check.py` from the project directory with Python 3.10 or later, NumPy and python-flint. The checker reads `certificate.json`. It uses rational arithmetic and signed integer arrays. The optimization that found the coefficients is outside the proof.

Let 25 distinct unit vectors be stationary for the Coulomb energy
\(E=\sum_{i<j} 1/|x_i-x_j|\) and satisfy \(E\le U=243.812760299\).
The calculation proves two necessary conditions.

* All pairwise chord lengths exceed **0.5838**.
* Every chord of length at most **0.925** is an exposed edge of the convex hull. In particular any pair omitted from a triangulation of its boundary has inner product strictly below 0.5721875.

The second result uses a plane through the pair and two witnesses on opposite sides. It includes pairs on nonsimplicial faces and makes no generic-position assumption.

## One marked pair

Write \(f(t)=(2-2t)^{-1/2}\), and let \(P_\ell\) be the Legendre polynomial with \(P_\ell(1)=1\).
Each row of the certificate supplies a polynomial \(h=\sum h_\ell P_\ell\).
The checker verifies \(h_\ell\ge 0\) for \(\ell>0\) and
\(1-rh(1-r^2/2)>0\) for \(0\le r\le 2\). Put

\[
B_n=\binom n2 h_0-\frac n2\sum_{\ell>0}h_\ell .
\]

The spherical harmonic addition formula writes \(P_\ell(z\cdot z')=\Phi_\ell(z)\cdot\Phi_\ell(z')\).
Summing \(h\) over pairs of an \(n\)-point set gives exactly
\(B_n+\tfrac12\sum_{\ell>0}h_\ell |\sum_z\Phi_\ell(z)|^2\).
The initial polynomial also satisfies
\(1-r(h(1-r^2/2)+U-B_{25})>0\) up to \(r=0.46\).
One chord this short would force \(E>U\) by retaining the extra contribution of that pair.

Now mark \(X,Y\) of chord length \(d\) and dot product \(t=1-d^2/2\). For any of the \(m=23\) other points \(z\), set
\(a=X\cdot z=1-r^2/2\) and \(b=Y\cdot z=1-s^2/2\).
Stationarity at \(X,Y\), dotted with \(Y,X\) respectively and added, gives

\[
 0=(1+t)/d+\sum_z F(z),\qquad
 F(z)=(b-ta)/r^3+(a-tb)/s^3.
\]

Apply the preceding bound to the 23 other points. For chosen vectors \(q_\ell\), set
\(L(z)=\sum q_\ell\cdot\Phi_\ell(z)\) and
\(C=\sum |q_\ell|^2/(2h_\ell)\) over shifted degrees with positive \(h_\ell\).
Completing the squares gives at least \(B_m+\sum_z L(z)-C\) for their internal energy.
Add \(c\ge-1/2\) times the stationary identity. In a chord band \([d_0,d_1]\), use
\(1/d\ge 3w_0/2-w_0^3(1-t)\) with \(w_0=1/d_1\), by convexity of \(f\). Consequently

\[
 E-U\ge\frac1m\sum_z R(z),\qquad
 R(z)=B_m-C-U+(1+c(1+t))(3w_0/2-w_0^3(1-t))
     +m(1/r+1/s+L(z)+cF(z)).
\]

For each successive separation band the checker proves \(r^3s^3R(z)>0\) on
\([d_0,2]^2\times[1-d_1^2/2,1-d_0^2/2]\) in \((r,s,t)\).
The previous bound supplies \(r,s>d_0\). This excludes the marked band.

### Polynomial shifts

Use coordinates
\(X=(p,q,0),Y=(p,-q,0), z=(u,v,w)\) with
\(P=p^2=(1+t)/2\) and \(Q=q^2=(1-t)/2\), taking \(p,q>0\).
Thus \(A=(a+b)/2=pu\), \(B=(a-b)/2=qv\), and
\(D_0=PQ-QA^2-PB^2=PQw^2\).
For each \(1\le\ell\le\texttt{lmax}\), \(k=0,2,\ldots\le\ell\), shift the real harmonic

\[
 N_{\ell k}P_\ell^{(k)}(u)\operatorname{Re}(v+iw)^k,
 \qquad N_{\ell k}^2=(2-\mathbf1_{k=0})(\ell-k)!/(\ell+k)!,
\]

where the superscript means differentiation. In this coordinate take
\(q_{\ell k}=\lambda_{\ell k}p^\ell q^k/N_{\ell k}\) and use zero for all remaining coordinates.
The contribution to \(C\) is \(\lambda_{\ell k}^2 P^\ell Q^k/(2h_\ell N_{\ell k}^2)\).
In \(L\), substitution of \(A,B,D_0\) clears all square roots. The two polynomial factors in `linear_cost` are \(p^{\ell-k}P_\ell^{(k)}(u)\) and \(p^k q^k\operatorname{Re}(v+iw)^k\).

## A nonedge forces two witnesses

Assume the marked segment is not exposed and \(d\le0.925\). Use only \(r,s\ge0.58\).
Define

\[
 S=d^2,\quad M=S-0.6728,\quad D=S-r^2-s^2,\quad V=r^2-s^2,
 \quad W=4S w^2=S^2-2SD-\frac{S D^2}{4-S}-V^2 .
\]

Here \(u=p+D/(4p)\) and \(v=-V/(4q)\).
If \(S<0.6728=2(0.58)^2\), then \(D<0\) for every other point, so the plane \(u=p\) exposes the pair.
We may therefore suppose \(0.6728\le S\le0.856\), \(0\le M<0.184\).
For \(D\ge0\) we have \(|V|\le M-D\) and

\[
 w^2\ge S/4-D/2-D^2/(4(4-S))-(M-D)^2/(4S)>0.34^2.
\]

Indeed the expression is concave in \(D\). At \(D=0\) use
\(0.6728/4-0.184^2/(4\cdot0.6728)\), and at \(D=M\) use
\(0.6728/4-0.184/4-0.184^2/(4\cdot3.144)\), as lower bounds.

A plane \(u+\alpha w=p\) exposes the pair if
\(u+\alpha w<p\) for every other point. Points with \(w=0\) satisfy this automatically.
Since there is no such \(\alpha\), the upper bounds on \(\alpha\) for \(w>0\) and lower bounds for \(w<0\) must conflict. Two distinct witnesses, one of each sign, satisfy

\[
 \sum_{\rm two}D/|w|\ge0 .
\]

On each witness \(D\ge-0.184/0.34\), using the preceding lower bound for \(|w|\) at the witness with nonnegative \(D\) and \(|w|\le1\) at the other.
Hence \(r^2,s^2\le0.856+0.184/0.34-0.58^2<1.04^2\).

### A rational estimate for the witness sum

For each witness,

\[
 \frac{q D}{|w|}=\frac{SD}{\sqrt W}
 \le G=\frac{D+V^2/10}{1-3D/2}.
\]

The denominator is positive since \(D\le M\). Write
\(A_*=3S-2-D(9S/4+1/(4-S))\). Directly,

\[
 S^2(1-3D/2)^2-W=V^2-SD A_* .
\]

For \(D\le0\) the right-hand side is nonnegative, giving the desired inequality after accounting for the sign of \(D\).
For \(D\ge0\), use \(9S/4+1/(4-S)<2.25\) to get \(A_*\ge 3M/4\).
When \(D\ge M/2\), we have \(SD A_*\ge M^2/4\ge V^2\), again giving the claim.
For \(0<D<M/2\), we have

\[
 W\ge S(S-M)-1.3M^2\ge 0.6728^2+0.43M>5D.
\]

The last inequality follows from \(M<0.184\) and \(5D<2.5M\).
Thus \(S(1-3D/2)/\sqrt W\le\sqrt{1+V^2/W}\le1+V^2/(2W)\), and multiplying by \(D\) proves the estimate.

### Final inequalities

It follows that the two witnesses satisfy \(\sum G\ge0\).
On every nonedge band in \([0.82,0.925]\), the checker verifies

* \(R+2\delta>0\) for \(r,s\in[0.58,2]\),
* \(R-(m-2)\delta-m\mu G>0\) for \(r,s\in[0.58,1.04]\), where \(\mu\ge0\).

The checker multiplies both by \(r^3s^3\), and the second also by \(1-3D/2\).
Use the second estimate at the two witnesses, the first at the remaining \(m-2\) points.
The constants cancel, giving \(\sum R>0\), a contradiction.

## Arithmetic and file format

All chord band endpoints are integers in units of \(10^{-4}\).
The coefficients `initial`, `h`, `c`, `mu` and `delta` are integers scaled by \(2^{40}\).
The array `q` contains the \(\lambda_{\ell k}\) in order of increasing \(\ell\) and then increasing even \(k\), scaled by \(2^{80}\).

The checker converts the exact rational power coefficients to tensor Bernstein coefficients on the indicated box. For each variable the matrix entry \((i,j)\) in degree \(n\) is the Bernstein coefficient of \(x^j\) on \([a,b]\),

\[
 \sum_{k=0}^{\min(i,j)}\binom jk a^{j-k}(b-a)^k\binom ik/\binom nk.
\]

It rounds down after multiplying all coefficients by a common power of two, checking magnitudes at most \(2^{61}\). Midpoint subdivisions in \(r,s\) use de Casteljau averaging, rounded down at each operation. Each sum has magnitude at most \(2^{62}\) and fits in a signed 64-bit integer. The child arrays remain lower bounds by monotonicity of averaging. Positive coefficients imply positivity on the whole closed box since the Bernstein basis is nonnegative and sums to one. A positive slice for a fixed Bernstein index in \(t\) remains positive through subdivisions in the other variables, so the checker can discard such slices.

## Related checks

With the covering bound in [fan/cover.py](../fan/cover.py) the same marked-pair argument also supplies [an upper bound for all chords on a face](EDGE_BOUND.md). An independent [proof of the short-edge counts](DENSITY.md) uses the covering bound and the two results above. The upper bound for cofacial chords is stronger than the last count row at 1.20.

The optional [search programs](search/) write proposed coefficients in their own directory. They use NumPy, SciPy, CVXPY and Clarabel. Sampling and continuous optimization in these programs serve only to find candidates. The three proof scripts read the checked JSON files alongside them, and do not load the search code.
