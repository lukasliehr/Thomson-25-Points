# Localization on the remaining triangulations

Use the [69-map reduction](../RESULTS.md) and its hypotheses, including stationarity, the energy cutoff \(E\le U=243.8127603\), the support condition, the upper bound on cofacial chords and the [bounds at graph distances two through five](../joint/README.md). Let \(P\) be the rational candidate center in the [labeling of graph 430](../contraction/kernel.py). Every row of \(P\) is a unit vector. We obtain three restrictions.

* **Graph 430.** In this labeling, the sum of the 69 squared errors in edge dot products is below **.399682**. The earlier [two-state calculation](../patterns/README.md) gave .514316.
* **All 69 maps.** For every possible triangulation in the list, there is a specified permutation to the candidate labels. A suitable orthogonal transformation then gives **root mean square chord displacement below .275** from \(P\). The label match is part of each certificate. No continuity through flips is required.
* **Graphs 430 and 429.** With the same labeling and the same orthogonal transformation as in the second assertion, **every** point has chord displacement below .592. This last assertion uses the [inertia bound](../tube/MOMENTS.md). With the [new inertia inequality](../rigorous/INERTIA.md), the same certificates give a strict bound of **.566**.

The reference in the second and third assertions is the same candidate center for all the graphs, including 429. The RMS estimate allows some individual displacements larger than .275. These bounds leave a gap to the [local stopping conditions](../tube/README.md).

The [37-map continuation](GAUGE.md) covers every individual point of every remaining map. It also passes from the polar alignment used here to the best orthogonal alignment with the same labels.

## Replay

From the project directory on a little-endian host with the project's Python packages and C++20 compiler, run

```sh
python -B focus/check.py --jobs 3
python -B focus/rows.py --jobs 3
```

The first command accepts `--only candidate` or `--only alignment`. The row calculation is optional and assumes the alignment result. Its unconditional statement here also assumes the earlier \(5/6\) inertia bound. The two tests with .45 are implications and do not assume that refinement to prove the .592 result.

The checkers import [the reference arithmetic](../contraction/kernel.py) and [lossless coefficient decoder](../enclosure/codec.py). In each xz file the first ASCII header ends at a blank line. The rest is encoded using that decoder. The candidate stream has one tree as in [the enclosure stage](../enclosure/README.md). Its leaf header is `L b eps` with integer penalty \(b/1000\) and tolerance in millionths. The other streams have a record per test, each with a single such leaf. The record header gives the ID and the 25-letter permutation, and for the individual tests additionally the bit mask selecting rows. Bit zero denotes vertex zero of the source map. The numeric arrays, ordering and checked tolerances are those of [the spline verifier](../consistency/README.md).

## Modified energy

All tests use the [same graph comparison](../consistency/proof.h). If a quantity \(D(X)\) is a constant plus a sum of univariate functions of pairwise dot products, a bound on \(E-\beta D\) requires adding \(\beta\) times each univariate term to its pair price and subtracting the constant times \(\beta\) from the result. Edge prices are split equally between the two triangles. Each nonedge price appears once.

In each C++ checker a derived class adds the new terms to the ordinary pair evaluator. The verifier constructs a 300-element array in graph pair order before any calls and the count is checked. The preprocessor substitution changes the type used in the existing interval maximizations. The ranges, angle identities, sign constraints, price cancellations and directed arithmetic are unchanged. The reported lower numerator uses scale \(2^{42}\). Acceptance uses integer or rational comparisons.

Write \(X\) for the matrix of the actual unit vectors, \(T=XX^T\), and \(G_l\) for the matrix with entries \(P_l(t_{ij})\) in Legendre polynomials. A fact needed below is that if the verifier reports a lower bound \(L\), its derivation gives the stronger inequality

\[
 E-\beta D\ \ge\ L+\frac12\sum_{l=1}^{13}\operatorname{tr}(Y_l^T G_l Y_l).
 \tag{1}
\]

Indeed each term is a squared norm by the addition formula. Expanding it cancels the corresponding pair prices and the trace loss. The remaining losses from upper bounds and nonnegative opposite-angle sums have the required signs. Here \(Y_l\) are the exact dyadic factors of the leaf. The second assertion will use the degree-two term instead of dropping every square.

## 1. Candidate edge errors

The first header of [candidate.xz](candidate.xz) specifies the 69 edges in lexicographic order and targets \(a_e\) on scale \(10^8\). The checker verifies \(|a_{ij}-p_i\cdot p_j|<5.1\cdot10^{-9}\) and equality of the labeled word to high ID 60. Use \(D=\sum_{e\in G}(t_e-a_e)^2\). The identity
\[
 (t-a)^2=\tfrac23 P_2(t)-2aP_1(t)+\tfrac13+a^2
\]
applies on edges. Each split covers both closed subintervals and [replay.cpp](replay.cpp) checks all 206 leaves. The worst upper value of \((U-L)/\beta\) is below .399680, on path `z000100000`. The difference from the sum at the true reference is bounded by \(4\cdot69\cdot5.1\cdot10^{-9}\), giving the asserted .399682. The tree uses 193,719,184 triangle-box visits on the development run.

## 2. A common coordinate span and an orthogonal alignment

Let
\[
 B=P^T P,\qquad H=PB^{-1}P^T,\qquad J=I-H.
\]
The checker bounds \(\|B-(25/3)I\|_F<.04\), hence \(B\succ8.29I\). Label \(X\) by the stored permutation, meaning that the source vertex \(i\) is associated to row \(\pi(i)\) of \(P\). In those labels
\[
 s=\|JX\|_F^2=\operatorname{tr}(JT)=22-2\sum_{i<j}H_{ij}t_{ij}.
\]

[alignment.xz](alignment.xz) has a header of 625 row-major approximations to \(H\) on scale \(10^9\), each checked within \(5.1\cdot10^{-10}\). These numbers are used in [projectproof.cpp](projectproof.cpp) with the exact constant 22. With the resulting \(D\), we have \(|s-D|<600\cdot5.1\cdot10^{-10}\). The graph list and every permutation are verified. The bound
\[
 (U-L)/\beta+600\cdot5.1\cdot10^{-10}<C
\]
holds with \(C=1.765\) on all maps, and \(C=1.750\) except on mixed ID 13002488. The check assigns a case by the actual comparison, independently of this description.

Let \(F\) have unit rows of degree-two features, so \(FF^T=G_2\). Since \(P_2(t)=(3t^2-1)/2\),
\[
 m=\|X^T X-(25/3)I\|_F=\sqrt{2/3}\,\|F^T\mathbf1\|.
\]
By (1), \(\|F^T Y_2\|_F^2\le 2\beta(C-s)\). For \(u=25Y_2^T\mathbf1/\|Y_2^T\mathbf1\|^2\), the checker bounds \(\|\mathbf1-Y_2u\|_1\le a\), \(\|u\|\le v\) exactly. Consequently

\[
 m\le .817\left(a+v\sqrt{2\beta(C-s)}\right). \tag{2}
\]

| \(C\) | \(a\) | \(v\) | Upper \(\beta\) |
|---:|---:|---:|---:|
| 1.750 | .230 | 1.640 | .100 |
| 1.765 | .130 | 1.620 | .087 |

Write \(X=PA+Z\), \(Z=JX\), \(A=B^{-1}P^TX\), \(K=A^TBA=X^TX-Z^TZ\). Then \(K\succeq(25/3-m-s)I\succ0\) by (2). Take the polar factor \(O\) with \(B^{1/2}A=O K^{1/2}\). Orthogonality gives
\[
 \|X-PO\|_F^2=s+\|K^{1/2}-(O^T B O)^{1/2}\|_F^2.
\]
For positive matrices, the Frobenius norm of the difference of square roots is bounded by the norm of the difference divided by the sum of the square roots of their least eigenvalues. This follows by diagonalizing the left and right multiplication operators in the difference of squares. Since the trace of \(K-O^T BO\) is \(-s\), and \(\|Z^TZ-(s/3)I\|_F\le\sqrt{2/3}\,s\), the result is

\[
 \|X-PO\|_F^2
 \le s+\frac{(m+.04+.817s)^2+s^2/3}
                {(\sqrt{25/3-m-s}+\sqrt{8.29})^2}.
\]

For each successive interval of width .001 in \([0,C]\), use its left endpoint in (2) and its right endpoint in this last expression. Outward-rounded Arb comparisons give a strict upper bound \(25(.275)^2\).

## 3. Individual rows

For each of the 25 source vertices on high IDs 59 and 60, [rows.xz](rows.xz) supplies a separate witness and the same permutation as in the second test. For a selected row \(i\) it bounds
\[
 y_i=\|Z_i\|^2+s/25<.295.
\]
Here \(\|Z_i\|^2=J_{ii}+2\sum_{j<k}J_{ij}J_{ik}t_{jk}\) since \(J^2=J\). [rowproof.cpp](rowproof.cpp) encloses each exact entry of \(J\) by adding a radius of \(2300/2^{42}\) to the interval for its rounded value. All 50 rows are required. The worst proved upper value is below .294306.

For any symmetric traceless three-by-three matrix its operator norm is at most \(\sqrt{2/3}\) times its Frobenius norm, by applying Cauchy–Schwarz to the other two eigenvalues. Thus the earlier inertia bound gives eigenvalues of \(X^TX\) in \([q-w,q+w]\) with \(q=25/3\), \(w=.681\). For \(s\) in a closed interval \([s_0,s_1]\) put
\[
 h=\sqrt{q+w},\quad l=\sqrt{q-w-s_1},\quad k=(h+l)/(2\sqrt q).
\]
All eigenvalues of \(K^{1/2}\) lie in \([l,h]\), and \(\|B^{1/2}-\sqrt q I\|_{op}<.007\). Also \(\|p_i B^{-1/2}\|=\sqrt{H_{ii}}<.348\). With the same polar factor as above this gives
\[
 \|x_i-kp_i O\|\le \sqrt{y_i-s_0/25}
       +.348\left((h-l)/2+.007k\right).
\]
Indeed \(p_i(A-kO)=p_i B^{-1/2}(O K^{1/2}-kB^{1/2}O)\). Using the scalar \(k\) absorbs the common contraction. The exact squared norm on the left is \((1-k)^2+k\|x_i-p_i O\|^2\). The checker subdivides \([0,1.765]\) at intervals of width .001 and verifies the desired strict displacement bound.

[rows.py](rows.py) also checks two conditional implications. If the inertia bound is tightened to .45, use \(w=.368\). The same row budget .295 would imply displacement below .570. In fact a budget .323 would then suffice for displacement below .600. These statements can be used with new row witnesses on other graphs. The 50-row calculation covers 430 and 429. The [additional row tests](GAUGE.md) cover the other 35 surviving maps.

### Using the two extreme eigenvalues together

The stronger calculation verifies $y_i<.29431$ on every one of the 50 rows. Let $-a,b$ be the smallest and largest eigenvalues of $X^TX-(25/3)I$. Since the trace is zero, the third eigenvalue is $a-b$. The [inertia estimate](../rigorous/INERTIA.md) gives
$$
a^2+b^2+(a-b)^2 < M^2,\qquad M=.425.
$$
Thus $a,b<.348$ and $2b\le a+\sqrt{2M^2-3a^2}$. On an interval $a\in[u,v]$ use $b\le\min(.348,(v+\sqrt{2M^2-3u^2})/2)$ and $a\le v$ in the preceding polar estimate. The checker uses 35 intervals of width .01 for $a$, combined with the same 1,765 intervals for $s$. This proves maximum displacement below .566 on 430 and 429, using no new row coefficients.

## Discovery

The [optional search](discovery/README.md) includes the aggregate objective, the projection prices, the row-selective prices and adaptive binary splits. Sampling determines which integer witnesses to propose. The two replay commands use no numerical search or solver.
