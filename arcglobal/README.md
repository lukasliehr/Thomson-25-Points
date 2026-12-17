# Four larger neighborhoods from a closest-chart argument

Let \(X\) be 25 distinct unit vectors stationary for the unordered Coulomb energy, with \(E(X)\le E(P_0)\), where \(P_0\) is the [rational feasible candidate](../local/README.md). Every global minimizer meets these hypotheses. Use the same [four labeled reference tuples](../tube/centers.py) as in the earlier [two-variable covers](../softplus/README.md).

**If any matching and orthogonal transformation puts \(X\) in one of these closed balls, \(X\) belongs to the candidate orbit.** The distance is the Frobenius norm of the entire displacement, before division by five for the RMS displacement.

| Label | Reference | Previous radius | New radius | Affine cutoff on \(\operatorname{tr}(J_PXX^T)\) |
|---|---|---:|---:|---:|
| 0 | Candidate | .2333 | **.3444** | .11355 |
| 1 | Saddle 9050 | .2333 | **.3444** | .11356 |
| 429 | Saddle 429 | .2205 | **.32964** | .10400 |
| 6066 | Saddle 6066 | .2382 | **.32964** | .10449 |

Here \(J_P=I-P(P^TP)^{-1}P^T\). The [entry comparisons](ENTRY.md) include a **.10360 affine cutoff at the midpoint** between the candidate and 9050. The whole radius-.750 tube about the tetrahedron of four reference vectors in the 300 unordered dot products is covered. The larger neighborhoods can overlap, so the conclusion at a saddle reference allows the candidate orbit.

The key extra information is that a counterexample can be tested at its closest reference in a normalized logarithmic distance. Other matchings then impose linear inequalities on the 45 directions transverse to the two plotted coordinates. These inequalities both restrict the domain and permit comparison centers whose gradients have a nonzero transverse component. No symmetry of \(X\), triangulation or combinatorial enumeration is assumed. The argument leaves configurations outside the certified regions unresolved.

## Verification

Run the earlier [local](../local/README.md), [separation](../marked/README.md) and [two-variable](../softplus/README.md) proofs. The affine cutoffs use [the inertia estimate](../metricplus/INERTIA.md). Then run the following from the project root using the same Python packages and C++20 environment.

~~~sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python -B arcglobal/run.py --jobs 4
~~~

There are 133 signed-remainder sectors, verified on 11,416 rational Bernstein leaves, and 116 successful matrix checks of order 1,175. The projected cover uses 2,610 terminal rectangles. The new stage takes about two minutes with four workers on Worldstream. The verifier regenerates the large matrices from small scalar files. [Numerical proposals](fit.py) do not need to be accurate, and a failure to verify any one of them aborts the run.

## 1. Selecting a chart

Denote the table's previous radii by \(r_l\) and its new ones by \(.984K_l\), with \(K_l=.350,.350,.335,.335\) in the displayed order. Suppose a contender outside the candidate orbit lies in at least one new ball. By the previous proof every alignment to every reference has distance strictly larger than its \(r_l\). Define
\[
 \chi(P,X)=-4\log\left(\prod_i\frac{1+p_i\cdot x_i}{2}\right),
\]
where a zero product gives \(+\infty\). Minimize \(\chi(P_l,X)/K_l^2\) over all four labels, permutations and orthogonal alignments. Compactness and the assumed close matching ensure attainment of a finite value.

For row distance \(d_i\), the factor is \(1-d_i^2/4\). Thus \(\chi\ge\sum d_i^2\). At distance at most \(.984K_j\), the product is at least \(1-(.984K_j)^2/4\), giving normalized value below .9835 by the scalar checks in [nearest.py](nearest.py). They use \(-\log(1-q)\le q+q^2/(2-2q)\). For the selected label \(l\) write \(K=K_l,\ P=P_l\) and \(\chi_0\) for the value before normalization. Then
\[
 r_l^2<\chi_0<.9835K^2 .
\]

Use the [stereographic chart and slice](../softplus/README.md#1-a-fixed-stereographic-gauge) with \(\tau=Vz,\ z=(w,s)\in\mathbb R^2\times\mathbb R^{45}\), \(I\prec V^T V\prec1.00001I\). The minimizing orientation enforces the slice. Here
\[
 \chi_0=4\sum_i\log(1+\|\tau_i\|^2/4)
 \ge4\log(1+\|\tau\|^2/4).
\]
Using \(\log(1+u)\ge u-u^2/2\) at \(\|\tau\|=K-2\cdot10^{-6}\) proves \(\|\tau\|<K-2\cdot10^{-6}\).

Apply the [half-plane relabeling](../softplus/README.md#2-selecting-a-half-plane) for this reference. The same proof works here with the distance cap .4 and denominator 1.90. Indeed all displacements along the tiny restoring rotation stay below .4 in total, the two difference bounds on the ambient tangent field remain 3 and 2, and the second derivative of the negative log product along rotations is at least \((25-8.4)/2-5(.4)/1.90>7\). The check reuses the actual near-symmetries and the bound on the sum of the transformed first columns. The restored field differs from the isometric image of the original field by less than \(2\cdot10^{-6}\). Since the logarithmic objective as a function of that field has gradient norm at most \(2K\), the restored orientation satisfies
\[
 w_0\ge-.0001,\qquad
 r_l/1.00001<\|z\|\le\|\tau\|<K,\qquad
 \chi(P,X)\le\chi_0+.00001 .
 \tag{1}
\]
The lower norm bound uses the 1-Lipschitz inverse chart. The global minimum over alignments defining \(\chi_0\) is unchanged by the relabeling and rotation of \(X\).

## 2. Linear inequalities from other matchings

For any other transformed and relabeled reference \(Y\) from label \(k\), including other matchings of the same label, we still have \(\chi(Y,X)\ge(K_k/K)^2\chi_0\). The file [aliases.txt](aliases.txt) gives 64 comparisons. Each row gives \(l,k\) and the permutation selecting the row of the native \(k\) reference to use at each \(l\) position. The code checks the permutation and converts the numerical alignment proposal into an orthogonal transformation by [orthonormalization](../softplus/domain.py). This subset need not exhaust the alignments.

Let \(\xi\) be the stereographic coordinate of \(Y\) about \(P\), and identify each two-dimensional row with a complex number in its own tangent frame. Direct substitution yields
\[
 \frac{1+y_i\cdot x_i}{1+p_i\cdot x_i}
 =\frac{|1+\overline{\xi_i}\tau_i/4|^2}{1+|\xi_i|^2/4}.
\]
Put \(m=\max_i|\xi_i|\), using an upper bound in the computation. The checker verifies \(mK<4\). For \(|u|<1\), the logarithmic series gives
\(\log|1+u|^2\ge 2\Re u-|u|^2/(1-|u|)\).
Applying this to the ratio and bounding \(\log(1+t)\le t\) gives
\[
 2\langle \xi,\tau\rangle
 \le \|\xi\|^2+\frac{m^2 K^2}{4-mK}+.00001+
 \begin{cases}
 K^2-K_k^2,&K\ge K_k,\\
 (1-K_k^2/K^2)r_l^2,& K<K_k.
 \end{cases}
 \tag{2}
\]
The signs in the two cases use the upper and lower bounds on \(\chi_0\) respectively.

Divide (2) by twice an upper bound on the norm of the last 45 entries of \(V^T\xi\). This gives a list of inequalities
\[
 n_j\cdot s+a_j\cdot w\le b_j,\qquad \|n_j\|\le1.
 \tag{3}
\]
The cover also takes selected pairwise sums divided by an upper bound on the norm of the summed \(n\) vectors. The choice of sums only affects efficiency.

## 3. Energy comparisons throughout the annuli

Let \(F(z)=E(X(Vz))\), \(g=DF(c)\), and \(v=z-c\) for a chosen center \(c=(c_w,c_s)\). The [signed remainder](SERIES.md) and [matrix proof](LIFT.md) establish
\[
 E(X)-F(c)-.8g\cdot v+\tfrac12 v^T P_*v\ \ge\ 10^{-8}\|v\|^2
 \tag{4}
\]
under the domain bounds for each row below. They use stationarity of \(X\) and the [separation](../marked/README.md) \(>.5838\).

Each row of [stations.txt](stations.txt) contains
\(l,x,y,R,\beta,\eta,M,\alpha,j,\lambda\).
The label \(l\) and the zero-based index \(j\) are integers. Divide every other entry by 1,000. The radius \(R\) bounds \(\|v\|\). Use the same positive weights \(m_i\) on the last 45 coordinates as the [previous proof](../softplus/README.md), writing \(\|s\|_m^2=\sum_{i\ge2}m_i z_i^2\).

**Rows with \(x=y=0\).** At \(c=0\), the quadratic correction is
\(z^T P_*z=\eta(\beta\|w\|^2-\|s\|_m^2)\).
These rows have \(R\ge K\) and prove the cone restriction
\[
 \|s\|_m^2\le\beta\|w\|^2-2e/\eta.
 \tag{5}
\]
For \(l=0\) use \(e=0\) since \(E(X)\le F(0)\), the verified gradient norm is below \(10^{-18}\), and \(\|z\|>.20\). Otherwise use \(e=F(0)-U-10^{-9}\ge0\), with \(U=243.812760299\), since the gradient norm is below \(10^{-9}\). When \(M>0\), the tail uses a preceding cone of slope \(M\), verified in the same chart. Its presence and order are checked.

**Shifted rows.** Set \(c_w=(x,y)\). A numerical solve proposes \(c_s\), and the verifier evaluates the actual gradient at that dyadic proposal. For \(j\ge0\) use the indicated original normal in (3) and check \(\|g_s+\lambda n_j\|<10^{-9}\). For \(j=-1\) set \(\lambda=0\) and omit the normal term. Use
\[
 v^T P_* v=\beta\|w-c_w\|^2-\eta\|v\|^2
\]
with \(\beta>\eta\ge0\). If \(M>0\), this comparison also requires \(\|s-c_s\|_m\le M\). By (3), (4) and \(\|v\|<1\), a contender must satisfy
\[
\begin{aligned}
 0\ge {}&F(c)-U-10^{-9}+.8 g_w\cdot(w-c_w)\\
 &+.8\lambda (n_j\cdot c_s+a_j\cdot w-b_j)
 -\tfrac12(\beta-\eta)\|w-c_w\|^2+\tfrac12\eta\|s-c_s\|^2 .
\end{aligned}\tag{6}
\]
The sign of the transverse gradient is important. It permits centers with nonzero transverse force when the nearest-reference inequalities compensate for it.

## 4. The complete planar calculation

[plane.py](plane.py) starts at \([-.0001,K]\times[-K,K]\). Each bisection visits both closed halves of the longer side. On a rectangle use exact integer coordinate extrema to enclose \(\|w\|^2\) between \(q_-\) and \(q_+\). Exclude a rectangle outside the disk of radius \(K\). Use (5) at \(q_+\) to bound \(\|s\|_m^2\) and then \(\|s\|^2\) by division by the smallest weight. Intersect the latter with the upper bound \(K^2-q_-\) and use (1) at \(q_+\) for its lower bound.

For each cut (3), if \(d\) is a lower bound for \(a_j\cdot w-b_j\), then both \(\|s\|\ge d\) and \(\|s\|_m\|(n_{ji}/\sqrt{m_i})_i\|\ge d\). Also \(\|s-c_s\|\ge d+n_j\cdot c_s\) for any comparison center. All triangle inequalities for these two norms can be used, including those from previous upper bounds on \(\|s-c'_s\|\).

Apply (6) only when both of its domain bounds hold on the current rectangle. The part before the final term is separably concave in the two coordinates, so its lower bound \(L\) is computed from interval endpoints. If \(L>0\) the rectangle closes. Otherwise a positive \(\eta\) supplies the bound \(\|s-c_s\|\le\sqrt{-2L/\eta}\). Compare to the lower bounds, or retain it to improve the domain bounds for further centers. A pair of disjoint strong-coordinate balls would also exclude the cell. The five sweeps and the depth cap are computational limits only. Any unresolved rectangle causes failure.

| Label | Matrix checks | Terminal rectangles | By nearest inequalities | By cone | By (6), including a displacement bound |
|---|---:|---:|---:|---:|---:|
| 0 | 31 | 597 | 78 | 7 | 512 |
| 1 | 33 | 835 | 115 | 25 | 695 |
| 429 | 29 | 609 | 101 | 15 | 493 |
| 6066 | 23 | 569 | 103 | 13 | 453 |

The four sets of bounds exclude every possible selected chart for a different orbit. This is a simultaneous argument. It assumes only the earlier smaller balls as already proved.
