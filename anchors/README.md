# Recovering four charges using four retained anchors

**Theorem.** For any minimizing configuration, use any hull triangulation and its labelling in the [25-map list](../remaining/left.txt). There is a choice from a finite list of four directed edges such that the other 21 labelled points, together with the edge choice, determine the four omitted points uniquely among compatible minimizers. Only **39 continuous coordinates** are required modulo rotations. There is also a uniform residual estimate for recovering the missing points.

[A contraction on four solid balls](SOLVER.md) supplies a reconstruction algorithm from arbitrary starting values under explicit length bounds.

In the [common frame](../refined/FRAME.md), the compact comparison on 25 words uses at most [32 ordered matchings](choices.txt) in total. The further reduction to 19 words permits the **same 14 choices on every word**. Each choice specifies four ordered pairs consecutively. Its first, third, fifth and seventh entries are the anchors. After the full 19-word proof run the following for the smaller list.

~~~sh
python -B anchors/check.py --jobs 4 --refined
~~~

This version reads the matching and choice files in the refined directory. For each of the 19 cases the verifier transports every directed pair by the checked permutation and verifies exactly the 14 distinct rows of the common list. In particular at least one of these **14 charts** applies to any global minimum. The costs depend on the actual chord lengths. No particular chart is assumed to work for the whole minimizing set.

The result uses exact force balance at just the four retained endpoints, and one matrix certificate per triangulation. No conformal correction, second variation or symmetry assumption enters its proof. The actual choice of edges may depend on the realization. A different choice in a second realization need not give the same four-point inverse.

## One small comparison per graph

Write $a_i,p_i$, $1\le i\le4$, for four directed edges on eight different labels. The $a_i$ are retained. Write $r_i=|a_i-p_i|$, $s_{ij}=|a_i-p_j|$ for $i\ne j$, and put $L=3.1$, $C=2.178$. Define the score
$$
 \mathcal S=\sum_i\left(1-\frac{1}{Lr_i^3}\right)_+^2+
 \sum_{i\ne j}\left(\frac{C}{Ls_{ij}^4}\right)^2 . \tag{1}
$$
After the [25-map proof](../remaining/README.md), run

~~~sh
python -B anchors/check.py --jobs 4
~~~

For each cyclic word the [certificate](match.xz) specifies a list of matchings and a positive multiplier $\beta$. The price is the mean $\overline{\mathcal S}$ over the list, with each term of (1) individually capped at 1. The [fixed-point verifier](price.cpp) checks
$$
 E-\beta\overline{\mathcal S}+.85\beta>243.8127603 . \tag{2}
$$
At a minimizer $E<243.8127603$ by the [feasible bound](../local/README.md). Hence some listed matching has score below .85, even before capping, since all its capped terms are nonnegative and below 1. Both of two proposed minimizing completions must satisfy (1) below .85 for the same matching in this comparison.

For the proof of (2) use [the harmonic, spline and angle inequality](../consistency/README.md). Add the indicated capped function times $\beta$ times its frequency to each pair's upper price, so it is subtracted in the final lower bound. This works independently for the edges and nonedges. The verifier checks the word, the eight distinct labels, the four edges, and that all twelve cross pairs are nonedges. Each multiplier is in thousandths. At the midpoint evaluate the positive part and cap by interval arithmetic. Before the cap, the derivatives of the two prices are respectively $6u(1-u)_+/r$ with $u=1/(Lr^3)$ and $-8(C/(Lr^4))^2/r$. Where a cap may be crossed, the derivative hull includes zero. Continuity and piecewise differentiability justify the segment bounds. All integer matrix and triangle tests are inherited from the spline verifier. The last column before the visit count in the output is a floating diagnostic. The decisive comparison uses signed integers at scale $2^{42}$.

## Force comparison

Fix a unit receiver $a$ and write $f_a(p)=(I-aa^T)p/|a-p|^3$. For unit $p,q$ at distances $r,s>0$ from $a$,
$$
 \frac{|p-q|}{(rs)^{3/2}}\ \le\ |f_a(p)-f_a(q)|\
 \le\ \frac{C |p-q|}{r^2s^2}. \tag{3}
$$
The left inequality is used only when $r,s\le\sqrt2$. The right inequality holds on the entire punctured sphere.

Write $r=2\sin u$, $s=2\sin w$, $0<u,w\le\pi/2$. The two force magnitudes are $\cos u/r^2$ and $\cos w/s^2$. Both squared differences in (3) split into the difference at equal azimuth and an azimuthal contribution. The latter is the product of the two azimuthal radii times the squared distance between azimuthal unit vectors. For the forces the product equals $\sin(2u)\sin(2w)/(rs)^3$, so the length ratio for this part is $(rs)^{-3/2}\le 2/(rs)^2$.

For the lower bound, take $R=\max(r,s)$. The polar difference in force magnitudes is at least $2\sqrt{1-R^2/4}\,|r-s|/(rs)^{3/2}$ by monotonicity of both factors and AM–GM. The polar chord is at most $2|u-w|\le |r-s|/\sqrt{1-R^2/4}$. Use $2(1-R^2/4)\ge1$.

For the upper bound put $x=\cos u\cos w$, $z=\sin u\sin w$. At equal azimuth the ratio of the force difference to the polar chord $2|\sin(u-w)|$, multiplied by $r^2s^2$, is
$$
 2(1+x)\frac{\sin((u+w)/2)}{\cos((u-w)/2)}
 =2(1+x)\sqrt{\frac{1+z-x}{1+z+x}} .
$$
The fraction increases with $z$ and $z\le1-x$. The result is at most $2(1+x)\sqrt{1-x}$, whose maximum at $x=1/3$ has square $128/27<C^2$. Take limits at equal angles or an antipode. The product form of the denominator in (3) allows the next comparison.

## Interpolating two endpoint estimates

Compare two completions $+$ and $-$ of the **same 21 ordered unit vectors**. Require only $r_i^\pm\le\sqrt2$, distinct points on each side and $\mathcal S^\pm<1$. Set
$$
 D_i^\pm=\min(L,(r_i^\pm)^{-3}),\qquad B_{ij}^\pm=C/(s_{ij}^\pm)^4\quad(i\ne j),\qquad B_{ii}^\pm=0 .
$$
Regard $D$ as a diagonal matrix. Since $\|LI-D+B\|_F=L\sqrt{\mathcal S}$, for all real vectors $v$,
$$
 v^T B^\pm v\le v^T(D^\pm-m_\pm I)v,\qquad
 m_\pm=L(1-\sqrt{\mathcal S^\pm})>0. \tag{4}
$$
No symmetry is needed for $B$. Each $D_i^\pm\ge m_\pm$ by testing coordinate vectors.

Let $d_i=|p_i^+-p_i^-|$, $b_i$ the norm of the difference of the two total tangential forces at $a_i$. The retained contributions cancel. From (3),
$$
 \sqrt{D_i^+D_i^-}\,d_i\le b_i+\sum_{j\ne i}\sqrt{B_{ij}^+B_{ij}^-}\,d_j .
$$
Multiply by $d_i$ and sum. For the cross sum apply Cauchy–Schwarz to the two quadratic forms with $v_i^\pm=d_i[(D_i^\mp-m_\mp)/(D_i^\pm-m_\pm)]^{1/4}$. Indeed $v_i^+v_i^-=d_i^2$ and the geometric mean of the two nonnegative summands $B_{ij}^\pm v_i^\pm v_j^\pm$ is the required summand. By (4) the cross sum is at most
$$
 \sum_i d_i^2\sqrt{(D_i^+-m_+)(D_i^--m_-)} .
$$
If any denominator vanishes, first decrease each $m$ slightly and pass to the limit. Another Cauchy–Schwarz inequality gives
$$
 \sqrt{D_i^+D_i^-}\ge
 \sqrt{(D_i^+-m_+)(D_i^--m_-)}+\sqrt{m_+m_-}.
$$
Consequently
$$
 \boxed{\quad\|d\|_2\le\|b\|_2/\sqrt{m_+m_-}.\quad} \tag{5}
$$
When both scores are at most .85 the divisor exceeds .24. A genuine minimizing completion has short lengths at most 1.175 by the [cofacial bound](../marked/EDGE_BOUND.md) and zero anchor forces. Two such completions agree by (5). For a trial only its residual is needed. A score below 1 suffices on the trial side. Inequalities (3)–(5) work unchanged for any number of disjoint directed edges.

## A bounded 39-dimensional search

Put one retained label at the north pole. Another retained label has absolute height below .615, since their other 20 squared heights sum to at most $8.54-1$ by [inertia](../metricplus/INERTIA.md). Put it on the positive first meridian. This leaves its height and 19 unit rows. Each row has two stereographic coordinates of modulus at most 1 if a hemisphere is chosen by a discrete bit. Equivalently use a single projection from the north pole, with modulus below 3.28 by [separation](../marked/README.md). A reflection can be handled by changing all second coordinates in sign.

[The enclosure test](box.py) uses a unit proposal at each missing label and checks the score and short-length guards for the trial. A radius from (5) encloses **all** compatible completions for that matching across the box. In particular a separate search of the eight omitted real coordinates is unnecessary. For sufficiently close trial data near a true solution, the derivative of the force map on the eight omitted tangent coordinates has minimum singular value at least .24 by (5), taking limits. The inverse function theorem applies. Trial failure is inconclusive. The [local stopping tests](BALLS.md) give finite regions of the remaining domain that already classify every compatible minimizer.
