# Ellipsoids in 39 retained tangent variables

This reduction uses one frame per [projection leaf](../../lens/UNION.md), computed from the **first** retained harmonic square. It provides two charts on the whole 13-map frontier of 1,962 leaves. In particular it works on all 993 leaves of map 59 and all 544 leaves of map 60. The [later exclusions](../README.md) remove five leaves of 66 and two of 13002487.

* With the [eight anchor choices](../../net/README.md), **39 real variables in a unit ball** suffice. The map into the 21 retained rows is a linear map followed by 21 scalar square roots. The four omitted points are determined by force balance. The ellipsoids below enclose the 39 tangent coordinates before rescaling to a unit ball.
* Without omitting rows, 39 tangent variables in a different ellipsoid and **eight small moment coordinates** specify all 25 rows. This latter chart is independent of the anchor proofs. A uniform inverse estimate on the eight-dimensional fibers is given below.

On 59 and 60, the retained ellipsoid volume is below \(6\cdot10^{-7}\) and \(2.5\cdot10^{-6}\), respectively, times the volume of a radius-.836 ball in the same dimension. A cube of simultaneous half-width **.008** in the unit ball gives entry into the local theorem for each of the eight choices. All 13 maps have corresponding outer and inner bounds below. After both whole-map exclusions this gives 1,955 leaves and 15,640 leaf–matching pairs.

These are sufficient search domains. The number of unclassified leaves is unchanged by the volume estimate itself. A projection leaf may still contain no minimizer.

## How to verify

Use the graph and angular results, the [centroid](../../metricplus/CENTROID.md) and [inertia](../../metricplus/INERTIA.md) bounds, the [verified projection export](../../lens/UNION.md#replay-and-export), and the [13-map list](../../closing/README.md). The retained chart also uses the inverse at score .976 in [net](../../net/README.md). The example filter uses the four-reference, 21-row radius .049 from the [partial matching calculation](../../net/BOXES.md) and the existing [Gram filter](../../lens/filter.py).

Run from the root with NumPy and python-flint. The checker reads the already verified numerators. It does not rerun their integer verification. The first command checks the results for arbitrary omitted sets and for the moment chart. The second restricts the forms directly to the eight prescribed choices. Neither needs a fit or a compiler.

~~~sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python -B bridge/rank/check.py
python -B bridge/rank/check.py --mode eight
python -B bridge/rank/entry.py
python -B bridge/rank/box.py
~~~

## Spectral frame and residual form

Write \(X\) for a minimizing tuple on the leaf, \(G=XX^T\). Use the exact \(C,q\) of [the first-harmonic estimate](../../lens/GRAM.md), so \(C\succeq0\) and \(\langle C,G\rangle<q\). Propose eigenvectors for the three least eigenvalues of \(C\), then orthonormalize the proposed columns with directed arithmetic. Let \(V\) be the resulting 25 by 3 matrix and put
\[
 \mu=25/3,\quad \gamma=\sqrt\mu,\quad B=\gamma V,\quad
 H=VV^T,\quad J=I-H,\quad L=V^TCV .
\]
Normalize the rows \(b_i\) of \(B\) to get \(p_i\) of \(P\). In every case \(e=\|B-P\|_F<.055\). In this text all norms without a subscript on arrays are Frobenius norms.

Align \(X\) by a right orthogonal transformation making \(Y=V^TX\) symmetric positive semidefinite. Then
\[
 X=VY+Z,\qquad Z=JX,\qquad Y^2=X^TX-Z^TZ .
\]
Take \(\alpha\) an upper bound on the maximum absolute row sum of \(L\). Define
\[
 W=J(C-\alpha I)J+H,\qquad
 b=q-8.1399\operatorname{tr}L+50\|JCV\| .
\]
By inertia, \(\operatorname{tr}(LY^2)\ge 8.1399\operatorname{tr}L-\alpha\|Z\|^2\). The cross term has modulus at most \(2\|JCV\|\|Y\|\|Z\|\le 50\|JCV\|\). It follows that
\[
 \boxed{\operatorname{tr}(Z^TWZ)<b.}
\]
The checker may round \(b\) upwards. It proves \(W\succ lI\) with a leaf-specific positive \(l\), checks \(s=b/l<.86\), and forms
\[
 M=b(W^{-1}-H).
\]
In particular \(\|Z\|^2<s\). In a direction \(A\) the absolute value of \(\langle A,Z\rangle\) is bounded by \(\sqrt{\operatorname{tr}(A^TMA)}\), by weighted Cauchy–Schwarz on the range of \(J\).

The least eigenvalue of \(Y\) is at least \(a=\sqrt{\mu-.1934-s}>0\). Denote by \(\operatorname{dev}\) the orthogonal projection onto traceless symmetric matrices. The norm of \(\operatorname{dev}(Z^TZ)\) is at most \(\sqrt{2/3}\,s\). Separating the trace and traceless parts of \(Y^2-\mu I\) and dividing by the least eigenvalue of \(Y+\gamma I\) gives
\[
 \|Y-\gamma I\|\le r=
 \frac{\sqrt{(.274+.817s)^2+s^2/3}}{a+\gamma},\quad
 \|X-B\|<d_0=\sqrt{s+r^2}.
\]
Consequently \(\|X-P\|<d=d_0+e\), and individually
\[
 \|x_i-p_i\|\le \sqrt{M_{ii}}+\|b_i\|r/\gamma+|\|b_i\|-1|.
\]
All rows have positive radial component. The bounds below are for the alignment of the full tuple.

| Maps | Joint distance to \(P\) | Largest row distance |
|---|---:|---:|
| 59 | .807 | .672 |
| 60 | .832 | .700 |
| All thirteen | .981 | .788 |

These centers need not be stationary or among the four references.

## Chart for any 21 retained labels

Let \(K\) contain 21 labels and \(D\) denote the other four. Optimize the alignment again on \(K\) by taking \(R\in O(3)\) such that \(T R\) is symmetric positive semidefinite for \(T=B_K^TX_K\). The distance from \(X_K R\) to \(B_K\) is at most \(d_0\) since the identity was available. Its distance to \(P_K\) is at most \(d<.99\).

The change of alignment is small to **second order** in the only part affecting the projected affine deformation. Indeed
\[
 T=\gamma Y-B_D^TX_D,\qquad \|B_D\|\le 2+e,\qquad \|X_D\|=2.
\]
The checker verifies \(\gamma a>2(2+e)\), so the symmetric part of \(T\) is positive definite. In particular \(\det T>0\) by continuity along the segment from the identity. Thus \(R\) is a rotation. In coordinates where its plane is 1,2, write \(T=(TR)R^T\). Then \(T_{11}+T_{22}\) equals the trace of the corresponding block of \(TR\) times \(\cos\theta\), and \(|T_{12}-T_{21}|\) equals that same trace times \(|\sin\theta|\). The former is at least \(2\gamma a-2(2+e)\) by the Frobenius bound on the two restricted columns. The latter is at most \((2+e)d_0\) by applying Cauchy–Schwarz after subtracting the symmetric term \(B_D^TB_D\). Hence \(\cos\theta>0\) and
\[
 |\tan\theta|\le u=\frac{(2+e)d_0}{2(\gamma a-2-e)},\qquad
 \|\operatorname{dev}(YR)\|\le\delta=r+\sqrt{2\mu/3}\,u^2/2 .
\]
Here \(\|\operatorname{dev}(R)\|=\sqrt{2/3}(1-\cos\theta)\) and \(1-\cos\theta\le \tan^2\theta/2\).

Take the 39-dimensional Euclidean space
\[
 \mathcal T_K=\{t\in\mathbb R^{25\times3}: t_D=0,\ b_i\cdot t_i=0,\ B^Tt=t^TB\}.
\]
There are 42 individual tangent variables and three independent rotation constraints, since \(B_K\) has rank three by invertibility of \(T\). The tangent projection of \(X_KR\), extended by zero, is in \(\mathcal T_K\). The radial subtraction does not affect the rotation constraint. Conversely any such projection specifies the retained unit rows by
\[
 x_i'=\sqrt{1-\|t_i\|^2}\,p_i+t_i \quad (i\in K)
\]
using the positive radial component. By [the inverse estimate](../../anchors/README.md#interpolating-two-endpoint-estimates), for any permitted matching with score below .976 these rows uniquely determine the four missing rows among compatible minimizers. The shape calculation itself uses no score hypothesis.

For every \(A\in\mathcal T_K\), \(V^T A\) is symmetric and traceless. Thus
\[
 |\langle A,t\rangle|\le \sqrt{\operatorname{tr}(A^T M A)}+\delta\|V^TA\|
 \le \sqrt{\operatorname{tr}(A^T M_* A)},\qquad
 M_*=(1+2\delta^2)(M+H/2).
\]
This uses \(ZR\) obeying the same residual inequality as \(Z\). The second inequality is Cauchy–Schwarz on two entries. Hence \(t\) belongs to the centered ellipsoid with shape matrix the compression of \(M_*\otimes I_3\) to \(\mathcal T_K\) in row order. Here a shape matrix \(S\succ0\) means \(t^TS^{-1}t\le1\). Equivalently every linear functional is bounded by the square root of its quadratic form in \(S\).

Dropping only the condition \(t_D=0\) gives the common space \(\mathcal T\) of dimension 47. Its ellipsoid controls **every** omitted set by eigenvalue interlacing. The \(j\)-th smallest semiaxis on \(\mathcal T_K\) is at most the \((j+8)\)-th smallest on \(\mathcal T\). The following strict bounds hold for arbitrary choices of the four omitted labels. GM means geometric mean of all 39 semiaxes.

| Maps | 1 | 5 | 10 | 20 | 30 | 39 | GM |
|---|---:|---:|---:|---:|---:|---:|---:|
| 59 | .471 | .490 | .523 | .596 | .688 | .790 | .600 |
| 60 | .490 | .512 | .545 | .619 | .719 | .820 | .625 |
| All thirteen | .566 | .593 | .625 | .699 | .826 | .961 | .715 |

For the eight actual choices, there are \(1962\cdot8=15696\) intersections before omitting any independently settled map. Compressing directly to the 39-dimensional spaces gives smaller bounds. All labels are transported from the common frame by the checked permutations.

| Maps | 1 | 5 | 10 | 20 | 30 | 39 | GM |
|---|---:|---:|---:|---:|---:|---:|---:|
| 59 | .450 | .471 | .498 | .577 | .679 | .781 | .577 |
| 60 | .465 | .491 | .519 | .594 | .699 | .814 | .599 |
| All thirteen | .536 | .570 | .605 | .686 | .796 | .954 | .690 |

For scale, compare Euclidean tangent volumes with **one** 39-dimensional ball of radius \(R=.836\) on maps 59 and 60, \(R=.969\) for a uniform bound. These are the earlier [joint chord radii](../../lens/UNION.md). A joint chord bound implies the same tangent norm bound in the corresponding reference chart. In the new coordinates the ratios are bounded by \((\mathrm{GM}/R)^{39}\).

| Maps | Arbitrary omitted set | Eight prescribed choices |
|---|---:|---:|
| 59 | \(3\cdot10^{-6}\) | \(6\cdot10^{-7}\) |
| 60 | \(1.2\cdot10^{-5}\) | \(2.5\cdot10^{-6}\) |
| All thirteen | \(8\cdot10^{-6}\) | \(2\cdot10^{-6}\) |

The benchmark uses a single Euclidean ball with the indicated radius. The chart center and axes vary by leaf. These are bounds per chart in its own orthonormal tangent space. They do not compare measures on the orbit space or give a speedup for the energy verifier.

## A second chart with no omitted rows

Consider the full tangent space \(\mathcal T\) above, in the alignment of the full tuple. Let
\[
 \mathcal N=\{v\in\mathcal T: B^Tv=0,\ \mathbf1^Tv=0\}.
\]
All references to tangent vectors in this section use the ordinary Euclidean norm in the ambient array. Let \(F\) be the orthogonal projection onto \(\mathcal T\) of the following eight parameter fields, where the three-vector \(a_0\) and the traceless symmetric matrix \(S\) together have norm \((\|a_0\|^2+\|S\|^2)^{1/2}\),
\[
 (a_0,S)\longmapsto \left(a_0/4 + .45 S b_i\right)_{i=1}^{25}.
\]
The checker constructs the five matrices of \(S\) in an orthonormal basis. It removes the radial components and then projects off the rotations. The test \(F^T F\succ .989^2 I\) proves that \(F\) has rank eight. In \(\mathcal T\) the matrix \(B^T v\) is already traceless symmetric. Consequently \(\mathcal N\) is the orthogonal complement of the range of \(F\) in \(\mathcal T\), and has dimension 39.

For \(t_i=x_i-(p_i\cdot x_i)p_i\), use the coordinates
\[
 y=\operatorname{proj}_{\mathcal N}t,\quad
 z(t)=\left(\frac14\sum_i x_i,\ .225\operatorname{dev}(X^TX)\right).
\]
The three and five dimensional parts of \(z\) lie in balls of radii \(.01645/4\) and \(.225\cdot .274\) by the stationary moment bounds. The projected part \(y\) is exactly the projection of \(Z\) onto \(\mathcal N\), since \(V^T v=0\) there. Its shape matrix is the compression of \(M\otimes I_3\) with no rotation allowance. The verified semiaxis limits follow.

| Maps | 1 | 5 | 10 | 20 | 30 | 39 | GM |
|---|---:|---:|---:|---:|---:|---:|---:|
| 59 | .428 | .454 | .476 | .535 | .665 | .768 | .553 |
| 60 | .447 | .471 | .497 | .561 | .694 | .795 | .575 |
| All thirteen | .502 | .530 | .565 | .634 | .787 | .916 | .657 |

### A uniform inverse bound

Write \(x_i=c_i p_i+t_i\), \(c_i=\sqrt{1-\|t_i\|^2}\), and \(d_i=\|x_i-p_i\|\). Work on the larger convex domain \(\sum_i d_i^2\le.99^2,\ d_i\le.82\). Indeed \(d_i^2=2-2c_i\) is convex in \(t_i\) on the unit disk. This contains the whole contender domain, with \(c_i>.66\).

The derivative of the moment map, restricted to \(\mathcal T\), obeys
\[
 \|Dz(t)-F^T\|_{\rm op}<.84,\qquad
 \|Dz(t)-F^T\|_{\rm F}<.92. \tag{1}
\]
Here is a rowwise proof. First replace \(b_i\) by \(p_i\) in the definition of the fields. Those modified fields give the exact adjoint derivative at \(t=0\). For a velocity \(v\) at one row, omit the subscript and set
\[
 w=Dx[v]=v-p(t\cdot v)/c.
\]
The centroid derivative error before scaling is \(w-v\). Its operator and Frobenius norms are both \(\|t\|/c\le g d\) where \(g=1.39\), since \(\|t\|^2/d^2=(1+c)/2\) away from zero.

The other derivative error before scaling by .45 is
\[
 D(v)=\operatorname{sym}(x w^T-p v^T),
 \qquad \operatorname{sym}(A)=(A+A^T)/2 .
\]
It already has trace zero. In the basis with \(p=e_1\), \(t=h e_2\), the image of \(v=e_2\) has first two diagonal entries \(-h,h\), off-diagonal entries \((2c-1-1/c)/2\) in that block and zeros elsewhere. Its squared norm is
\[
 2h^2+\tfrac12(2c-1-1/c)^2
 = d^2\big[2+(1-c)(1/c+1/(4c^2))\big] \le f^2 d^2,\qquad f=1.65.
\]
The image of \(e_3\) is orthogonal to the first image and has squared norm \(d^2/2\). The combined operator bound on summing rows follows from Cauchy–Schwarz. For the Frobenius bound sum squares over input directions. Restoring \(B\) adds at most \(.45e\) to the operator norm and \(\sqrt{2}\cdot .45e\) to the Frobenius norm, because there are two tangent inputs per row. Explicitly the two bounds are
\[
 .99\sqrt{(g/4)^2+.45^2 f^2}+.45e,\qquad
 .99\sqrt{(g/4)^2+.45^2(f^2+1/2)}+\sqrt2\cdot .45e .
\]
The scalar checker verifies (1).

Let \(D_0=(F^TF)^{1/2}\) and \(Q_0=F D_0^{-1}\), so \(t=y+Q_0 v\) in orthonormal coordinates. For a fixed \(y\), the derivative in \(v\) of \(z(y+Q_0v)\) differs from \(D_0\) by less than .84 in operator norm. Integration along a segment in the convex fiber gives
\[
 \|z(y+Q_0v)-z(y+Q_0v')\|\ge (.989-.84)\|v-v'\|.
\]
Thus these coordinates are injective throughout the domain. For a desired moment \(z_*\) on a nonempty fiber one can iterate
\[
 v\longmapsto v+D_0^{-1}(z_*-z(y+Q_0v))
\]
followed by nearest-point projection onto the closed convex fiber. This has contraction constant at most \(.84/.989\), and any true solution is fixed. A fixed point of the projected iteration still requires testing the moment equation.

### Euclidean volume in the original tangent variables

The absolute Jacobian of \(t\mapsto(y,z(t))\) in orthonormal coordinates is \(|\det(D_0+E)|\) with \(\|E\|_{\rm op}<.84\) and \(\|E\|_F<.92\). For \(A=D_0^{-1}E\), set \(u=.85\) and \(r_0=.92/.989\). Then \(\|A\|_{\rm op}<u\), \(\|A\|_F<r_0\). By the min–max principle the \(j\)-th smallest singular value of \(I+A\) is at least one minus the \(j\)-th largest singular value of \(A\). On \([0,u]\), \(-\log(1-x)\le x+1.5x^2\) by the positive power series and the endpoint test. Applying this to the eight singular values and using Cauchy–Schwarz yields
\[
 |\det(D_0+E)|\ge .989^8\exp(-\sqrt8 r_0-1.5 r_0^2)>.017.
\]

One can therefore restrict the 47-dimensional tangent domain to the part with \(y\) in its ellipsoid and \(z\) in its two moment balls. By injectivity and change of variables, its Euclidean volume divided by the volume of a radius-\(R\) ball is at most
\[
 \frac{2\cdot41\cdot43\cdot47}{\pi}
 \frac{\mathrm{GM}^{39}(.01645/4)^3(.225\cdot .274)^5}{.017 R^{47}} .
\]
The first factor is the product of the three Euclidean unit ball volumes in dimensions 39, 3 and 5 divided by the one in dimension 47. At \(R=.836\) the bound is **below \(10^{-13}\) on 59 and \(5\cdot10^{-13}\) on 60**. At \(R=.969\) it is **below \(10^{-13}\) on all thirteen maps**. The domain measured here consists of the necessary inequalities in the full tangent chart. It includes a continuum of trial coordinates and is measured before imposing exact equilibrium.

## What the numerical tests certify

[check.py](check.py) uses the positive matrix test of [kernel.py](../../contraction/kernel.py) and Arb arithmetic. Numerical eigensystems only suggest witnesses. The frame, leakage, diagonal estimates and lower bound on \(W\) are verified again. In the routine checking a compression, let \(A_0\) denote the shape before compression and \(L_0\) the columns spanning the excluded space. Project a numerical basis proposal \(Z_0\) exactly by
\[
 Y_0=Z_0-L_0(L_0^TL_0)^{-1}L_0^TZ_0,\quad
 G_0=Y_0^TY_0,\qquad H_0=Y_0^TA_0Y_0.
\]
Here the matrices represent exact quantities enclosed by outward intervals. The checker uses row sums to certify \(G_0\succ .9999999 I\), \(H_0\preceq D\) for a positive diagonal \(D\). The compressed squared semiaxes are the generalized eigenvalues of \((H_0,G_0)\). By min–max they are bounded in increasing order by the sorted entries of \(D/.9999999\). The same holds for the outer ellipsoid obtained by using \(D\) in place of \(H_0\). The table maxima are checked after outward rounding to integers in units of \(10^{-7}\).

[box.py](box.py) exposes the latter outer ellipsoid directly for a retained choice. It takes \(u\) in the ordinary 39-dimensional unit ball and sets
\[
 t=Y_0 G_0^{-1}D^{1/2}u.
\]
The inverse on the tangent space is \(u=D^{-1/2}Y_0^Tt\). The support inequality for \(t\) bounds \(\|u\|\) by one. All variable names in these formulas refer to the current choice, so keep the same chart object when subdividing.

For a new box, take one task from `domains()` and one zero-based matching index. The routine `Chart(task, index).test(box)` takes 39 Arb intervals. It checks the unit ball, radial caps and the retained local test before attempting the force inverse. In the retained test let \(t^*\) be the tangent coordinates of one aligned reference on the same positive hemisphere and \(h=\max_i\|t_i^*\|\). If \(x\) bounds \(\|t-t^*\|\), the derivative norm of the unit-row reconstruction on the segment is at most \(1/\sqrt{1-(x+h)^2}\) when \(x+h<1\). Consequently \((x+h)^2+(x/.049)^2<1\) suffices for the [retained local theorem](../../net/BOXES.md). The numerical alignment only selects an orthogonal test copy.

An **open** result still requires subdivision or a different argument. The example uses one leaf on the native map for each reference, projects a numerical center onto each retained chart and checks 39 simultaneous interval half-widths of .008 on 59 and 60 and .0068 on 1320. It can bound the tangent error using the error at the box midpoint plus the operator norm of the embedding times the Euclidean box radius. All 32 boxes pass the local test. An example box need not meet its leaf cuts. The coverage requirement for a global proof remains every leaf and every matching.

## Uniform inner boxes in the retained charts

The [inner-box check](entry.py) gives an explicit local-orbit region in each retained chart. Use the same score and partial-matching assumptions. Write the retained tangent coordinates as \(t=Su\), where \(S\) is the square root of the compressed shape in any orthonormal coordinates. Thus \(u\) varies in a unit ball of dimension 39. The same argument applies to the enclosing factors used by [box.py](box.py) whenever their operator norm is below the stated speed. The speed is checked directly for the ambient shape,
\[
 M_* \prec v^2 I, \qquad v=.830 \text{ on 59 and 60},\qquad v=.970 \text{ elsewhere}.
\]
This suffices for \(\|S\|_{\rm op}<v\) on any restriction.

Use a reference \(X_*\) from the four labels under the common frame permutations, with any initial orthogonal alignment. Put \(a_*=\|X_*-B\|\), \(Y_*=V^TX_*\), \(Z_*=JX_*\). For any omitted set of four labels, rotate the reference again on the retained rows by \(R_*\) so that \(B_K^TX_{*,K}R_*\) is positive semidefinite. The checker requires \(\mu>(2+e)^2+\gamma a_*\), giving a positive definite symmetric part before the last rotation. Use the rotation-plane argument from above. Starting from \(B_K^TB_K\) instead of \(\gamma Y\), the perturbation matrix has Frobenius norm at most \(\gamma a_*\). Thus the absolute tangent of the new angle is bounded by
\[
 u_*=\frac{\sqrt{2\mu}\,a_*}{2\mu-(2+e)^2-\sqrt{2\mu}\,a_*}.
\]
The two-dimensional trace of the unperturbed matrix is at least \(2\mu-\|B_D\|^2\), and the perturbations of both this trace and the skew difference are bounded by \(\sqrt{2\mu}\,a_*\). Put \(\delta_*=\|Y_*-\gamma I\|+\sqrt{2\mu/3}\,u_*^2/2\).

The retained tangent projection of the rotated reference has norm at most \(a_*+e\) by optimal alignment on \(K\). To bound its unit ball preimage \(u_c\), extend to all labels by using the full rotated tuple and remove the scalar and skew parts of \(VY_*R_*\) in the three-column frame. This leaves the same projection onto \(\mathcal T_K\). The residual part is \(Z_*R_*\), and the frame part has norm at most \(\delta_*\). Its squared norm in the inverse shape is at most \(2\delta_*^2\), since \(M_*\succeq H/2\) and the two subspaces are invariant. Compression cannot increase the squared inverse-shape norm of a projected vector, by the support inequality. Therefore
\[
 \|u_c\|^2\le\operatorname{tr}(Z_*^TM_*^{-1}Z_*)+2\delta_*^2 .
\]

Except on 1912, the checker finds a common reference on every leaf for which \(a_*+e<.48\) and the displayed upper bound is below \(.95^2\). Center a 39-dimensional cube at \(u_c\), with simultaneous half-width \(w=.008\) on 59 and 60 and \(w=.0068\) otherwise. Then \(.95+\sqrt{39}w<1\), so the entire cube lies inside the unit ball. For \(x=v\sqrt{39}w\), the test
\[
 (.48+x)^2+(x/.049)^2<1
\]
proves local classification across the cube. This uses the inverse derivative bound of the previous section. The reference label may depend on the leaf. Its optimal retained rotation may depend on the omitted set.

On 1912 we work with each of the eight choices separately. Write \(P_T\) for orthogonal projection onto the retained tangent space in 63 variables, and \(A_*=M_*[K,K]\otimes I_3\). The inverse shape on this space extended by zero is
\[
 J_*=P_T(P_TA_*P_T+I-P_T)^{-1}P_T.
\]
Choose an orthogonal alignment of a reference and let \(t_*\) be its individual tangent components, requiring positive radial components. Its rotation constraint need not hold. A numerical solve proposes a nearby tangent vector, which the checker projects by \(P_T\) to get \(c\). With \(w=.0002\), \(b_*=\sqrt{39}w\), \(h=\max_i\|t_{*,i}\|\) and \(x=\|c-t_*\|+v b_*\), verify
\[
 c^TJ_*c < (1-b_*)^2,\qquad (h+x)^2+(x/.049)^2<1.
\]
These checks put the entire cube about \(S^{-1}c\) in the unit ball and in the local classification region.

An inner box describes a forbidden subdomain for a different minimizing orbit, conditional on the corresponding leaf and matching. It need not meet all edge, hull and score restrictions. It does not certify exclusion of a whole leaf.

The [recorded run](replay.txt) has one line per map after the progress messages of each chart check. The first two integers are the map and its leaf count. In the first check the next two entries are the upper bounds for joint and individual distance. The remaining entries use the columns of the two semiaxis tables, in the order moment chart followed by arbitrary omissions. The second check reports only the seven semiaxis columns for the eight choices. For `entry.py` the third column is the minimum number of references passing on a leaf, minimized also over the eight choices on 1912. At least three references pass on each leaf of 59, and all four pass on every leaf of 60. The script's final two decimal columns are diagnostic only.
