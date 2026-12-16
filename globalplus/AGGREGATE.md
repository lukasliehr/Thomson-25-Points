# Thirty uniformly positive Hessian directions

Let $X$ be stationary for the 25-point Thomson energy on the unit sphere, with all chords at least .5838 and unordered energy $E\le U=243.8127603$. Use the intrinsic Hessian $H$ on the 50 real tangent coordinates, in orthonormal frames. For the $2\times2$ diagonal block at vertex $i$, let $a_i$ be half the difference between its two eigenvalues.

The following inequalities hold before the graph enumeration.
$$
\boxed{\frac1{25}\sum_i a_i^2<15.48,\qquad
41\operatorname{tr}H-\operatorname{tr}(H^2)>12371.47,\qquad
42\operatorname{tr}H-\operatorname{tr}(H^2)>12972.52.}
$$
In particular **at least 30 eigenvalues are strictly above .25**. The estimates below apply at the stationary tuple. Propagation to nearby tuples needs a separate [Hessian continuity argument](../stiffness/README.md).

| Number of eigenvalues | Guaranteed strictly above from the 41 comparison | From the 42 comparison |
|---:|---:|---:|
| 26 | 2.18 | 2.22 |
| 27 | 1.75 | 1.78 |
| 28 | 1.29 | 1.309 |
| 29 | .79 | .797 |
| 30 | .25 | .244 |

The [separation proof](../marked/README.md) supplies the chord hypothesis for a minimizer. After the [pointwise estimates](RADIAL.md), run `python -B globalplus/aggregate.py`. This uses the standard library, [aggregate.json](aggregate.json), and [the same rational polynomial checks](radial.py). The three records use 89, 97 and 97 terminal Bernstein intervals. Verification took under half a second on Worldstream.

## 1. The trace objective

On a pair let $r$ be the chord, $t=1-r^2/2$ and $c=1-r^2/4$. The azimuth of the other endpoint as seen from $x_i$ is $\phi_{ij}$. Put $e_{ij}=(\cos 2\phi_{ij},\sin 2\phi_{ij})^T$. At an antipode an arbitrary meridian may be used. From the [single-point derivative](RADIAL.md#spokes-and-signed-targets) the half-trace $l_i$ and half-difference $a_i$ obey
$$
 l_i=\tfrac12\sum_{j\ne i}\frac{2-c}{r^3},\qquad
 a_i=\|A_i\|,\qquad A_i=\sum_{j\ne i}\frac{3c}{2r^3}\,e_{ij}.
$$
The diagonal block is $l_i I$ plus a symmetric traceless matrix with first row $A_i^T$. The single-point bounds give $L<l_i<R$ with $L=10.68$, $R=13.971$.

The off-diagonal block between tangent directions $u,v$ at $x_i,x_j$ has bilinear form
$$
 (u\cdot v)/r^3+3(u\cdot x_j)(v\cdot x_i)/r^5.
$$
In frames pointing toward the other endpoint along their common meridian and sharing a perpendicular unit vector, its diagonal entries are $(1+c)/r^3$ and $1/r^3$, with zero off-diagonal. This follows from $-t+3c=1+c$. Squared norms extend continuously to antipodes.

Using $l_i^2\le(L+R)l_i-LR$, for a number $z>0$ we obtain
$$
 2z\operatorname{tr}H-\operatorname{tr}(H^2)\ \ge\
 50LR-2\sum_i a_i^2-\sum_{i\ne j}W_z(r_{ij}),\tag{1}
$$
$$
 W_z(r)=\frac{1+(1+c)^2}{r^6}+(L+R-2z)\frac{2-c}{r^3}.
$$
All sums with $i\ne j$ are ordered. We will bound the two subtracted terms together, using $z=20.5,21$. For the independent mean-square estimate we set $W=0$. Otherwise $W=W_z$.

## 2. A linear map using each chord residual once

Use normalized spherical harmonic features $\Phi_k$ and $S_k=\sum_i\Phi_k(x_i)$ as in the [addition formula](../metricplus/CENTROID.md#harmonic-notation). Write
$$
 w_k=\frac{2(k-2)!}{(k+2)!},\qquad
 D_k(t)=\sqrt{w_k}(1-t^2)P_k''(t)\quad(k\ge2).
$$
For each choice of pole $x_i$, the cosine and sine features of order two are two orthonormal coordinates in the degree-$k$ feature space. Denote the two-row extraction matrix by $B_{ik}$. In fixed coordinates this means
$$
 B_{ik}\Phi_k(x_j)=D_k(t)e_{ij},\quad
 B_{ik}B_{ik}^T=I_2,\qquad B_{ik}\Phi_k(x_i)=0 .
$$
Changing the pole preserves the inner products of features by the addition formula, so it is an orthogonal change of basis on their span.

For a record use $g=\sum g_kP_k$, $Q=\sum_{k\ge2}q_k P_k$ and $\mu\ge0$. The checker proves $g_k\ge0$ for $k\ge1$ and
$$
 P(r)=\mu/r-g(t)-W(r)\ge0 .
$$
With $D=2\mu U-625g_0+25g(1)$ we have
$$
 \sum_{k\ge1}g_k\|S_k\|^2+2\sum_{i<j}P(r_{ij})
 \le D-\sum_{i\ne j}W(r_{ij}) . \tag{2}
$$
This is the addition formula with the polynomial diagonal removed.

Define
$$
 b(r)=\frac{3c}{2r^3}-(1-t^2)Q''(t),\qquad
 v(r)=b(r)^2/P(r)
$$
with $v=0$ at $P=0$, where the polynomial check below also forces $b=0$. The stacked vector $A=(A_i)$ is the image of
$$
 \big((\sqrt{g_k}S_k)_{k\ge1},(\sqrt{2P(r_{ij})})_{i<j}\big)
$$
under a linear map $T$. Its harmonic block at $i,k$ is $q_k B_{ik}/\sqrt{w_k g_k}$ for $k\ge2$. The column for unordered pair $ij$ has blocks $b e_{ij}/\sqrt{2P}$ and $b e_{ji}/\sqrt{2P}$ at the endpoints. All other entries vanish. A zero denominator uses a zero block. The test $d_k\ge0$, $w_k g_k d_k\ge q_k^2$ justifies this for harmonics and bounds the harmonic contribution to $TT^T$ above by the block matrix with $ij$ entry $\sum_{k\ge2}d_k B_{ik}B_{jk}^T$. In particular the harmonic diagonal is bounded by $(\sum d_k)I$.

## 3. Comparing two local order-two frames

Use the meridian frames from Section 1. The two diagonal entries of $B_{ik}B_{jk}^T$ are
$$
 C_k(t)=w_k\left[(1-t^2)^2P_k^{(4)}(t)-4t(1-t^2)P_k'''(t)
 +2(1+t^2)P_k''(t)\right],
$$
$$
 D_k^*(t)=4w_k\left[(1-t^2)P_k'''(t)-tP_k''(t)\right] .
$$
The mixed entries vanish. Reversing a transverse axis may change the sign of the second entry, which is used only in absolute value.

To verify these formulas, apply the tangent Hessian operators $\partial_{aa}-\partial_{bb}$ and $2\partial_{ab}$ to the addition formula in the first pole variable, using unit tangent directions $a$ along the meridian and $b$ perpendicular to it. In these traceless combinations the second fundamental form terms cancel. The resulting two functions of the other point $y$ are
$$
 P_k''(t)\left((a\cdot y)^2-(b\cdot y)^2,\ 2(a\cdot y)(b\cdot y)\right),
$$
which give the preceding extraction rows after multiplication by $\sqrt{w_k}$. Apply the same operators in $y$, with meridian direction $a'$ toward the first pole and the same $b$. Now $a\cdot y=a'\cdot x_i=\sqrt{1-t^2}$ and $a\cdot a'=-t$. The product rule gives the displayed entries. At antipodes take limits along a common meridian.

Write $C=\sum d_k C_k$ and $D_*=\sum d_k D_k^*$. For a test vector in the 50-dimensional output space write $(x_i',y_i')$ for its block at $i$ in the order-two frame pointing toward $j$. These primed coordinates depend on the pair. In particular $x_i'$ is the component along $e_{ij}$. The pair contributes to the upper quadratic form for $TT^T$, outside the harmonic diagonal, at most
$$
 2C x_i' x_j'+2D_* y_i' y_j'+\tfrac12v(x_i'+x_j')^2 .
$$
The first and last terms together are bounded above by
$\max(-C,C+v)((x_i')^2+(x_j')^2)$
by the two eigenvalues of their $2\times2$ form. The other term is bounded by $|D_*|((y_i')^2+(y_j')^2)$. The use of a single column for each unordered residual is important for the $-C$ alternative.

## 4. A directional majorant at each label

For the auxiliary polynomials $h=\sum h_kP_k$, $p=\sum_{k\ge1}p_kP_k$ and $p_4=\sum_{k\ge4}p_{4,k}P_k$, set
$$
 R_0=a/r+p(t)-s,\qquad R_4=(1-t^2)^2p_4^{(4)}(t).
$$
The code verifies on $[.5838,2]$
$$
 h(t)\le a/r,\qquad R_0+R_4\ge\max(-C,C+v),\qquad
 R_0-R_4\ge |D_*| . \tag{3}
$$
Now fix the test vector's block at $i$. If it is nonzero and has direction angle $\psi_i$ in its fixed order-two frame, the fractions of its squared norm in the two primed coordinates are $\cos^2(2\phi_{ij}-\psi_i)$ and $\sin^2(2\phi_{ij}-\psi_i)$. Thus the total charge from the pairs to this squared block norm is at most
$$
 \sum_{j\ne i}\left[R_0(r_{ij})+R_4(r_{ij})\cos(4\phi_{ij}-2\psi_i)\right].
$$
The choice of tangent axis shifted by $\psi_i/2$ turns this into a sum of radial and order-four features. The shift may be made separately for each label.

By the [same completion of squares on the other 24 points](RADIAL.md#harmonic-matrices), with only $h$ as a pair polynomial, this last expression is at most
$$
 aU-276h_0+12\sum_{k\ge1}h_k+
 \sum_{k\ge1}\frac{p_k^2+p_{4,k}^2( k+4)!/[2(k-4)!]}{2h_k}-24s .
$$
The order-four term is absent below degree four and vanishing denominators require zero numerators. In detail the internal energy of those 24 points times $a$ is at least $276h_0-12\sum_{k\ge1}h_k$ plus the feature shifts minus the square-completion cost. Adding the 24 spoke energies times $a$ and using $a\ge0$ gives the bound.

Adding $\sum d_k$ for the harmonic diagonal gives a uniform bound $\rho$ for $\|TT^T\|_{\rm op}$. With (2) this proves
$$
 \sum_i a_i^2\le \rho\left(D-\sum_{i\ne j}W(r_{ij})\right).
$$
In the mean-square record $W=0$ and the verified $\rho D$ is below $25(15.48)$. For the other records $\rho<1/2$. The bracket is nonnegative, so $2\sum_i a_i^2+\sum_{i\ne j}W\le D$. Inserting this into (1) gives the two stated trace inequalities.

## 5. Arithmetic and eigenvalue counts

[aggregate.py](aggregate.py) reads integer coefficients from [aggregate.json](aggregate.json) divided by `scale`. `shift` selects $z$ in (1), with zero reserved for the mean-square test. `z` in the data is the constant $s$ in $R_0$. The coefficient lists `g,h` start at degree zero, `p` at one, `q,d` at two and `p4` at four. The checker uses rational inequalities and [integer Bernstein subdivision](RADIAL.md#exact-checks). For the quotient in (3) it checks $x=r^6P\ge0$, $y=r(R_0+R_4-C)\ge0$ and
$$
 xy\ \ge\ r\,\big(r^3 b\big)^2.
$$
This avoids dividing by any quantity that could be zero.

The infinitesimal rotations lie in the kernel of the intrinsic Hessian by stationarity and rotational invariance. Their dimension is three since the points are distinct and cannot all be parallel. Thus only 47 eigenvalues need to be counted. For $0<\tau<z$, $\lambda(2z-\lambda)$ is at most $z^2$ everywhere and at most $\tau(2z-\tau)$ when $\lambda\le\tau$. If at most $k-1$ eigenvalues exceeded $\tau$, the trace comparison would have upper bound
$$
 (k-1)z^2+(48-k)\tau(2z-\tau).
$$
Each entry in the table gives a strict contradiction to this bound. This proves positive directions at the stationary tuple without assuming it is a local minimum.
