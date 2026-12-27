# Recovering five charges from ten receiver forces

This is a global reduction to **37 continuous variables and at most eight choices per map** on the [eleven surviving maps](../left.txt). Take a minimizing configuration in the indicated graph labeling. For at least one of the finite choices on its map, retaining 20 rows determines the other five uniquely among compatible minimizing completions. A trial error estimate is available on the same choice. The selected choice has a scalar score below the map-specific cutoff, at most .9962. On map 59 apply the relabeling below before selecting a leaf.

A receiver is a retained vertex at which we use the tangent force equation. For each missing charge we use **two** receivers, the other vertices of a triangular face. Subtract their forces after parallel transport along the common chord's minor arc. This subtraction gives a strong response at the missing vertex of the face and cancels part of the responses from other missing vertices. The same cancellation works over finite differences between completions. The [previous inverse](../../anchors/README.md) uses one receiver per omitted charge and retains 21 rows.

The eight choices can depend on the map. A single leaf with labels held fixed needs all 16 choices on 59. With the projection bound these choices give 37 coordinates in a Euclidean unit ball. An alternative uses **37 actual triangulation edges**, with one extra orientation bit on five of the 88 map–choice combinations. The theorem does not by itself exclude an entire map or establish a runtime saving. No symmetry of a minimizing configuration is needed.

## Verification

Run the following commands at the project root on a proof host. The first script uses Python's standard library and GCC with C++20. The other scripts use the usual Python packages. The independent prerequisites are the [map reduction](../README.md), [support bound](../../globalplus/SUPPORT.md), [separation](../../marked/README.md), [graph distances](../../joint/README.md), [spline comparison](../../consistency/README.md) and their prerequisites. The ellipsoid and trial code additionally use the [first harmonic chart](../rank/README.md).

~~~sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python -B bridge/ell/check.py
python -B bridge/ell/chart.py
python -B bridge/ell/lengths.py
~~~

The three independent parts of the first command are `--part near`, `--part far` and `--part prices`. The finite-difference tests use three receiver-length intervals for each of the two cases. Both children of each subdivision are required. No optimization is needed for verification.

The [Worldstream log](replay.txt) records the six direct exhaustive geometry runs and the separate final price and chart checks. The near runs took 131,730,803 binary boxes and the far runs 353,985,355. Together they used about 633 processor seconds. The price lines give the map, number of weighted choices, integer weight sum, raised energy numerator, tolerance, diagnostic score bound and triangle visits. Only the exact comparisons decide acceptance.

## A difference of two receiver forces

Write the two unit receivers as \(A=(s,0,c), B=(-s,0,c)\) with
\[
 a=|A-B|,\quad s=a/2,\quad c=\sqrt{1-s^2}.
\]
In the tangent frames \(((c,0,-s),(0,1,0))\) at \(A\) and \(((c,0,s),(0,1,0))\) at \(B\), subtract the components of the two forces from the same unit source \(p=(x,y,z)\). For \(r=|A-p|,t=|B-p|\), the result is
\[
 F(p)=\big((cx-sz)r^{-3}-(cx+sz)t^{-3},\ y(r^{-3}-t^{-3})\big).
\]
Projecting onto these frames already removes the radial components. They are parallel along the connecting great circle. The second axis may have either sign if the same choice is used at both receivers.

Fix \(L=4.35\), \(C=1.925\), and let \(\kappa\) be given by the following table. Either adjacent entry works at a shared endpoint.

| Receiver chord \(a\) | \([.5838,.63]\) | \([.63,.8]\) | \([.8,1.168]\) |
|---|---:|---:|---:|
| \(\kappa\) | 1.27 | 1.30 | 1.43 |

Use the normalized difference \(f=F/(\kappa\sqrt a)\). Put
\[
 P(r)=\left(1-\frac1{Lr^4}\right)_+^2,\qquad
 D(p)=L\left(1-\sqrt{\frac{P(r)+P(t)}2}\right),\qquad
 H(p)=C\sqrt{\frac{r^{-8}+t^{-8}}2}.
\]
Two inequalities drive the proof. In both of them the receivers are fixed.

1. For \(p,p'\) on the same side of the plane of the receivers through the origin, require both chords of each source in \([.5838,1.168]\) and, for each source,
\[
 |y|\ge\frac{.812\,rt}{1.168\,c}.
\]
Then
\[
 \|f(p)-f(p')\|\ge\sqrt{D(p)D(p')}\,|p-p'|. \tag{1}
\]
2. For both chords of each source in \([.925,2]\), with either choice of sides,
\[
 \|f(p)-f(p')\|\le\sqrt{H(p)H(p')}\,|p-p'|. \tag{2}
\]

The two conditions apply, respectively, to a source on the common face and a source nonadjacent to both receivers. Indeed the plane of any face has height \(h>.812\), hence circumradius \(R<.584\). Every edge is shorter than \(2R<1.168\). The area of the face with vertices \(A,B,p\) is \(art/(4R)\), so \(ac|y|=|\det(A,B,p)|=hart/(2R)\). Nonedges have chord above .925. A proof of (1) and (2) by interval bounds is given below.

## Score and uniqueness

Each choice consists of five triples of distinct labels \((A_i,B_i,p_i)\), with all 15 labels distinct. The first two labels are receivers, the third is omitted. For every \(i\) the triple is a face. If \(j\ne i\), the label \(p_j\) is adjacent to neither receiver in row \(i\). Use \(f_i,D_i\) for the corresponding difference and lower coefficient, writing \(D_i=D_i(p_i)\). Let \(H_{ij}=H_i(p_j)\) for \(j\ne i\), with diagonal zero. The score is
\[
 S=\frac54\sum_i (1-D_i/L)^2+
   \frac{20}{21}\sum_{i\ne j}(H_{ij}/L)^2. \tag{3}
\]
This is a sum of univariate functions. The square in the first term is the mean of \(P\) on the two incident chords. The second uses the mean of \((C/(Lr^4))^2\) on the two cross chords.

Write \(D\) for the diagonal matrix and \(H\) for the off-diagonal matrix. For all real vectors \(v\),
\[
 v^T H v\le v^T(D-mI)v,\qquad m=L(1-\sqrt S).
\]
In fact apply weighted Cauchy–Schwarz to \(v^T(I-D/L+H/L)v\). The squared factor from the matrix entries is (3), and that from \(v\) is
\[
 \frac45\sum_i v_i^4+\frac{21}{20}\sum_{i\ne j}v_i^2v_j^2
 =\frac{21}{20}\|v\|^4-\frac14\sum_i v_i^4\le \|v\|^4 .
\]
Here \(\sum_i v_i^4\ge\|v\|^4/5\). In particular \(D_i\ge m\).

Consider two completions \(+,-\) of the same 20 ordered unit rows. Suppose they have the stated near and far guards, consistent sides for each near source, and \(S^\pm<1\). Two minimizing completions with the same map automatically have consistent sides. At least one triangular face uses only retained rows since five vertices meet fewer than 46 faces. The orientation of this face determines the common sign of the determinants of all cyclic faces in a radial projection from the interior origin.

For the total tangent forces, take the normalized difference at each receiver pair. Let \(b_i\) be the norm of the change in this two-vector between the completions, and put \(d_i=|p_i^+-p_i^-|\). All retained contributions cancel. From (1) and (2),
\[
 \sqrt{D_i^+D_i^-}\,d_i\le b_i+
    \sum_{j\ne i}\sqrt{H_{ij}^+H_{ij}^-}\,d_j .
\]
Multiply by \(d_i\), sum and use the [two-endpoint interpolation](../../anchors/README.md#interpolating-two-endpoint-estimates). For clarity, write \(q_i^\pm=D_i^\pm-m_\pm\). The cross term is at most the geometric mean of \((v^\pm)^TH^\pm v^\pm\) for \(v_i^\pm=d_i(q_i^\mp/q_i^\pm)^{1/4}\). Each such form is at most \(\sum_i d_i^2\sqrt{q_i^+q_i^-}\). Decrease both margins slightly and take limits if a denominator vanishes. Since
\(\sqrt{D_i^+D_i^-}\ge\sqrt{q_i^+q_i^-}+\sqrt{m_+m_-}\), this proves
\[
 \boxed{\|d\|_2\le\frac{\|b\|_2}{\sqrt{m_+m_-}}.} \tag{4}
\]
For two equilibria the right side is zero. For one trial and one equilibrium only the trial residual is required. This is a global estimate on compatible completions. It also gives bounded error for numerical root proposals without certifying a solution exists.

## One integer comparison per graph

The files under [certificates](certificates/) contain positive weights \(w_j\) on choices of five triples. Let \(b=\sum_j w_j\). The [price verifier](price.cpp) computes a lower bound \(N/2^{42}\) for
\[
 E-\sum_j w_j(S_j-1).
\]
It adds \(5w_jP(r)/8\) to the pair functions for each incident receiver chord and \(10w_j(C/(Lr^4))^2/21\) for each cross chord, then adds \(b\) to the resulting lower bound. The original signed angles, transfers and nonnegative pressures are unchanged. Only the pair functions and their derivatives change. The interval routines use
\[
 P'(r)=8(1-w)_+w/r,\qquad w=1/(Lr^4)
\]
and derivative \(-8/r\) times the cross term itself. These slopes are continuous including at the positive-part transition.

Every minimizer has \(E<U=243.8127603\). Some choice therefore satisfies
\[
 S_j < 1+(U-N/2^{42})/b < .9962 .
\]
The checker uses exact rational comparisons with the actual numerators. The corresponding margin in (4) exceeds .0082. The table counts the weighted records in the certificate. A choice can depend on the configuration.

| Map | Choices | Upper bound on selected score |
|---:|---:|---:|
| 56 | 8 | .954 |
| 57 | 8 | .960 |
| 59 | 16 | .9924 |
| 60 | 8 | .9962 |
| 1320 | 8 | .953 |
| 1911 | 8 | .985 |
| 1912 | 8 | .988 |
| 1921 | 8 | .916 |
| 2028 | 8 | .967 |
| 2450 | 8 | .945 |
| 2464 | 8 | .969 |

On map 59 the second eight choices are the images of the first eight under [the cyclic automorphism](../stress/check.py). The verifier checks the permutation, each cyclic word and the images of the ordered triples. If a choice in the second half works, relabel the tuple by the inverse permutation to use the corresponding first-half choice. This argument uses the whole domain of the word. **Relabel before locating the projection leaf**, because its cuts need not survive the permutation. Thus one may globally cover the 1,955 leaves with eight choices each, giving 15,640 intersections. To test a single fixed labeled leaf independently, retain the second half.

Each decompressed file has one header line with map ID, cyclic word, count and tolerance in millionths. A line per choice gives its integer weight at scale \(2^{42}\) followed by the five triples of zero-based labels in order. The rest holds 9,826 signed little-endian 32-bit integers at scale \(2^{26}\) in the [24-column spline format](../../lens/README.md). Every occurrence of a chord is counted. Discovery enumerated sets of five omitted vertices with a triangular face at each whose two other vertices are adjacent to no other omitted vertex. It added choices scoring well at the currently relaxed solution and retained earlier ones via a nonnegative linear combination. Finally it repeatedly removed choices of low weight and refitted the rest. The search is unnecessary for checking the witnesses.

## The finite-difference proof

This section justifies the five-dimensional box tests in [secant.cpp](secant.cpp), [far.cpp](far.cpp) and [polar.cpp](polar.cpp). Write \(p,p'\) for two source points and \(d=p-p'\), \(m=(p+p')/2=(X,Y,Z)\). Use \(r,t\) and \(r',t'\) for their respective chords. The squared target multiplier in (1) before normalization is
\[
 R_0= a\kappa^2D(p)D(p').
\]
For (2) use \(R_0=a\kappa^2 H(p)H(p')\). The program first tries the direct scalar comparison of \(\|F(p)-F(p')\|^2\) and \(R_0\|d\|^2\). It also uses the following secant form, so boxes intersecting the diagonal do not require division by \(\|d\|\).

Let
\[
 U_r=\tfrac12(r^{-3}+(r')^{-3}),\qquad
 D_r=\frac{2(r^2+rr'+(r')^2)}{(r+r')r^3(r')^3}
\]
and define \(U_t,D_t\) in the same way. Then \(r^{-3}-(r')^{-3}=D_r(A\cdot d)\) and the analogous identity holds at \(B\). Use
\[
 K_A=cX-sZ,\quad K_B=cX+sZ,\quad
 W_+=D_r K_A+D_t K_B,\quad W_-=D_r K_A-D_t K_B .
\]
The product difference formula gives
\[
 F(p)-F(p')=\begin{bmatrix}u^T\\v^T\end{bmatrix}d,
 \quad
 \begin{aligned}
 u&=(c(U_r-U_t)+sW_+,\ 0,\ -s(U_r+U_t)+cW_-),\\
 v&=(sY(D_r+D_t),\ U_r-U_t,\ cY(D_r-D_t)).
 \end{aligned}
\]
For the upper comparison the Gram matrix of these two rows can directly be compared to \(R_0 I\). For either comparison, exploit \(m\cdot d=0\). Whenever \(m\ne0\), project both rows onto \(m^\perp\) and compare the Gram matrix to \(R_0 I\). This is sufficient also for the lower comparison because the restricted linear map has a two-dimensional domain and range. The determinant test uses the two diagonal signs and the strict positivity of the determinant of the appropriate difference. At \(m=0\) only upper tests can be needed, and no division by \(\|m\|^2\) is used unless the denominator interval is strictly positive.

The program can enclose a projected Gram entry either as
\[
 u\cdot v-\frac{(u\cdot m)(v\cdot m)}{\|m\|^2}
 \quad\text{or as}\quad
 \frac{(u\times m)\cdot(v\times m)}{\|m\|^2}.
\]
In particular
\[
 (u\times m)_2=-s(U_r+U_t)X-c(U_r-U_t)Z+D_r K_A^2-D_t K_B^2,
 \qquad (v\times m)_2=Y W_-,
\]
where component 2 means the middle one. The other cross-product entries use the displayed rows directly.

### Domains and symmetry

In (1) use the five variables \((a,r,t,r',t')\), taking both normal coordinates positive by reflection. For one source,
\[
 x=\frac{t^2-r^2}{2a},\qquad z=\frac{4-r^2-t^2}{4c},\qquad
 y=\sqrt{1-x^2-z^2}.
\]
Drop a box with negative upper bound on the radicand. Intersect with the lower bound for \(y\) in (1). For tighter first components also use
\[
 cx-sz=\frac{t^2-a^2-(1-a^2/2)r^2}{2ac},\qquad
 cx+sz=\frac{a^2+(1-a^2/2)t^2-r^2}{2ac}.
\]
Interchanging sources or receivers preserves the norm of the force difference. The latter interchange replaces \(x\) by \(-x\) in the receiver coordinates. Thus the least of the four chords may always be called \(r\). The program restricts using only these inequalities, retaining ties.

For (2) the [far-side cover](polar.cpp) takes \(a,r,w,r',w'\) with \(.925\le r,r'\le2\) and \(0\le w,w'\le1\). Set \(q=1-r^2/2\), \(j=\sqrt{1-q^2}\), \(k=j(1-2w^2)\) and use
\[
 x=sq+ck,\quad z=cq-sk,\quad |y|=2jw\sqrt{1-w^2},\quad t^2=r^2+2ax.
\]
These formulas parameterize the circle of radius \(j\) in the tangent frame of \(A\), including the degenerate circle at the antipode. Reflect to make the first normal coordinate nonnegative, and check **both signs** for the other. Again take \(r\) least, intersect \(t^2,(t')^2\) with the resulting bounds and use the exact chord and frame expressions together. For example \(cx+sz=(1-a^2/2)k+acq\).

### A rescaled upper comparison

For (2) an additional enclosure multiplies the secant rows by \((rr')^2\), so the squared right hand side is
\[
 \frac{a\kappa^2 C^2}{2}
 \sqrt{(1+(r/t)^8)(1+(r'/t')^8)} .
\]
With \(w=(r+r')/2\), \(z=((r-r')/(r+r'))^2\) in this paragraph only, write
\[
 \begin{aligned}
 U&=(rr')^2 U_r=w(1+3z)/(1-z),\\
 D&=(rr')^2 D_r=(3+z)/(w(1-z))=2(1/r+1/r'-1/(r+r')),\\
 G&=(1-q_A^2)D-q_A U
   =w\left(\frac{2+z+z^2}{1-z}-w^2(1-z^2)/4\right),\qquad
 q_A=1-\frac{r^2+(r')^2}4 .
 \end{aligned}
\]
For \(t,t'\) multiply the corresponding expressions by \((rr'/(tt'))^2\). The alternative for \(D\) decreases with each argument. The checker also splits \(G\) into \(w(2-w^2/4)\) and \(w((3z+z^2)/(1-z)+w^2z^2/4)\). The first summand is increasing through \(w=1.6\). Since \(K_A^2=X^2+Z^2-q_A^2\), the rescaled middle component of \(u\times m\) is
\[
 G_A-G_B-(1-X^2-Z^2)(D_A-D_B).
\]
This permits the two expressions \(1-X^2-Z^2=1-\|m\|^2+Y^2\) and \(\|m\|^2=1-\|d\|^2/4\) in the same comparison. The rescaled tests are just additional sufficient ways to verify (2).

### Interval rounding

The geometry executables use IEEE binary64 with round-to-nearest, correctly rounded square root, no fast math and implicit contraction disabled. The checker passes short decimal endpoints and the exact constants are enclosed by widening them. In each interval operation the endpoint result \(z\) of a rounded addition, subtraction, multiplication, division or square root is widened in the required direction by \(2^{-43}(1+|z|)\). This covers the single rounding error and rounding of the widening itself. For instance, the first error is below \(2^{-51}(1+|z|)\), the magnitude of the computed adjustment exceeds \(2^{-44}(1+|z|)\), and the last addition costs less than \(2^{-51}(1+|z|)\). This also covers underflow. Negation, sign changes and choosing extrema of rounded values require no extra margin. Splits are made at exact binary numbers selected from the current interval. Both closed halves must pass.

The arithmetic is far from overflow. The chord denominators are above .58, \(c>.8\) and the denominator \(1-z\) in the rescaling exceeds .65, using \(|r-r'|\le1.075\) and \(r+r'\ge1.85\). Even the unenforced coordinate formulas have interval endpoints of magnitude below 5. The only possible tiny divisor is the positive lower endpoint on \(\|m\|^2\). Such an endpoint comes from a widened addition or subtraction. A positive result after subtracting the adjustment has magnitude at least \(2^{-96}\) since its two binary64 arguments are at least \(2^{-43}\). Before such divisions the Gram products and the rescaling have absolute values below \(2^{60}\) using the preceding bounds. Products in the two-by-two comparison are consequently below \(2^{400}\). A failed intersection used to skip a box means incompatible intervals. For intersections used merely to tighten an expression, any actual point of the box lies in both enclosures. Subdivision failure or exhaustion of the visit limit prevents acceptance. Sampling options in the far executables are for discovery only. The driver requires the exhaustive mode and a completed proof.

## The 37-dimensional ellipsoid

The [retained tangent construction](../rank/README.md#chart-for-any-21-retained-labels) works for 20 rows with a slight change in scale. Keep its notation \(V,B=\gamma V,P,e,Z,M,d_0,r,a\) here only, so \(a\) is now the lower bound on the smallest singular value of \(V^T X\). In particular \(e<.055,\ d_0<.99\) and \(a\ge\sqrt{25/3-.1934-.86}\). Write \(K\) for the retained labels in the original map order. The projection comparison giving these inputs is unchanged.

With \(n\) omitted labels, the two omitted blocks of \(B\) and \(X\) have norms at most \(\sqrt n+e\) and \(\sqrt n\), respectively. The retained polar argument therefore works if \(\gamma a>\sqrt n(\sqrt n+e)\), with
\[
 t_n=\frac{(\sqrt n+e)d_0}{2\gamma a-\sqrt n(\sqrt n+e)},\qquad
 b=\tfrac12\sqrt{2\mu/3},\qquad \delta_n=r+b t_n^2.
\]
The available shape for the retained tangent space is the compression of \((1+2\delta_n^2)(M+VV^T/2)\otimes I_3\). For \(n=5\) the scalar test passes. To compare it to \(n=4\), use
\[
 t_4\ge t_5\frac{2}{\sqrt5}
       \left(1-\frac{1+(\sqrt5-2)e}{2\gamma a-4-2e}\right).
\]
The scalar checker bounds \(t_5\), \(\delta_5\) and \(4\delta_5 b(t_5^2-t_4^2)\) and verifies
\[
 1+2\delta_5^2\le1.024(1+2\delta_4^2).
\]
One may use the four-omission shape times 1.024 before restricting. The 20 retained directions are represented by 40 tangent coordinates subject to three independent linear rotation conditions, since the retained block of \(B\) has rank three. The radius bound \(d_0+e<.99\) still forces every retained row to have positive radial component after the new alignment.

Each resulting space of dimension 37 is a subspace of the 39-dimensional space obtained by restoring one arbitrary omitted label. By interlacing, its \(j\)-th smallest semiaxis is bounded above by \(\sqrt{1.024}\) times the previous \((j+2)\)-th semiaxis limit for arbitrary omissions. Using the earlier bounds at indices 5, 10, 20, 30 and 39 with multiplicities 3, 5, 10, 10 and 9 gives a geometric mean below **.650 on 59, .677 on 60 and .778 on all eleven maps**. The longest semiaxis is below one on all of them.

[chart.py](chart.py) builds a linear embedding of a 37-dimensional unit ball into the tangent space by the outward diagonal enclosure of [the rank verifier](../rank/check.py). It then takes 20 positive radial square roots. The upper bounds by interlacing above are for the exact compressed shapes before the final diagonal enclosure. To use the code on one chart, take a task in the form returned by [chart_tasks](../frontier.py) and a zero-based choice index from the indicated graph's matching table.

~~~python
from bridge.frontier import chart_tasks, frontier
from bridge.ell.chart import Chart

task = next(t for t in chart_tasks(frontier()) if t[0]["leaf"] == "60_1010100011")
chart = Chart(task, 0)
~~~

The method `test(box, proposals)` takes 37 Arb intervals and a dictionary on the five omitted labels. Each trial direction is normalized. The code checks the guards of (1) and (2) and the score of the trial. It computes the differences of the two tangent forces at each receiver pair. For example, with \(w=A\cdot B\) the first axes are \((wA-B)/(ac)\) and \((A-wB)/(ac)\). The common second axis can be taken as \((A\times B)/(ac)\). Intervals for both the trial and the solution have the same receiver pair. At a strip boundary an upper bound on the residual can use the least available normalization.

When (4) gives an error \(d\), enlarge every trial dot product by \(\sqrt j\,d\) for its number \(j\) of omitted endpoints. This follows by the triangle inequality and Cauchy–Schwarz. The implementation then calls [the existing necessary tests](../../lens/filter.py) in the common labels. An **open** result leaves that box unresolved. A complete cover requires every leaf and every choice on that leaf unless another proof applies. The trial code is an enclosure method, with no claim of convergence for arbitrary initial proposals.

## Alternative input of 37 measured edge lengths

[The plan construction](lengths.py) gives an input in physical lengths for each of the 88 map–choice combinations after the automorphism reduction. It requires the five-point theorem and the geometric prerequisites, independently of the projection comparison. The script starts at a retained triangular face. Normalize its first vertex to \((1,0,0)\) and its second to \((t,\sqrt{1-t^2},0)\), where \(t=1-r^2/2\) uses the first measured chord. Choose the overall reflection so that cyclic faces have positive determinant.

At each attachment, \(A,B\) are known unit rows and \(C\) is new. Measure \(AC,BC\), which are both actual edges. Write \(x=A\cdot C, y=B\cdot C\), computed from those lengths, and \(t=A\cdot B\) from the known rows. Then
\[
 C=\frac{(x-ty)A+(y-tx)B+
          \sigma\sqrt{1-t^2-x^2-y^2+2txy}\,(A\times B)}{1-t^2}.
\]
This follows from the two dot products and the unit norm. The base need not be an edge. It has \(t<.84\) by separation. Both known endpoints make angles less than \(\arccos(1-1.168^2/2)\) with \(C\), so \(t>2(1-1.168^2/2)^2-1>-.80\). The denominator is therefore uniformly positive. For a cyclic face use \(\sigma=1\). For a free attachment keep both signs, including the case of zero radicand.

The construction adds a face whenever two of its vertices are already known. If this gets stuck, try a free attachment using two known neighbors of a new label. The precise search order is immaterial. The checker verifies the parents, adjacency, signs, all retained labels, and \(1+2\cdot18=37\) distinct measured edges. It succeeds with **no** free attachments on 83 choices, and **one** free attachment on three choices of map 60 and two of map 1911. This gives 93 discrete plans counting the extra signs. In particular every choice on 59 uses only oriented faces.

The intervals and the trial supplied to `lengths.test` are in map order, with the proposals rotated into the initial frame. As in the tangent chart, a successful trial enclosure can be followed by the Gram filter. The examples on four reference tuples are checks of the interval implementation only. The input boxes have simultaneous half-width \(10^{-17}\) in the edge version and \(10^{-8}\) in unit-ball coordinates. They may miss a required edge cut, and a different leaf or choice can still be open.

## Why an inverse iteration exists

A theoretical contraction is also available on sufficiently small branches of the missing-point chord bounds. This construction explains how one could recover the missing rows without betting on a numerical solver. It is not required by the interval tests.

Fix the retained rows and choose lower bounds \(D_i^0\) for the diagonal coefficients and upper bounds \(H_{ij}^0\) for the cross coefficients. Require the score (3) at these bounds to be strictly below one, with \(0<D_i^0\le L\). The true score has strict slack, so by uniform continuity of the chord functions on the closed guarded ranges a sufficiently fine finite mesh covers all eligible cases. For the \(j\)-th missing point let \(P_j\) be the compact set of rows satisfying its own guards and all these bounds for its column. Enforce the near side by the signed support inequality. Empty sets discard that branch.

On \(P_j\) the map \(p\mapsto f_j(p)\) is injective by (1). For \(i\ne j\), the map \(g_{ij}\) taking \(f_j(p)\) to \(f_i(p)\) has Lipschitz constant \(H_{ij}^0/D_j^0\) by (1) and (2). Extend each to the entire two-dimensional plane with the same constant. To see the extension step for a map \(g\) with constant \(h\) on a compact set, for a new input \(v\) minimize over \(y\) the maximum of
\[
 \|y-g(x)\|^2-h^2\|v-x\|^2
\]
over the domain. At the minimizer the vector \(y\) is a convex combination of active \(g(x)\), since otherwise strict separation gives a descent direction. The weighted average at those points is nonpositive by the pairwise Lipschitz bounds, using the identity expressing variance as half the weighted average of squared pair differences. Thus this value of \(y\) extends the map. Add a countable dense set one point at a time and take continuous limits.

Let \(c_i\) be the normalized force differences from the retained rows alone. With \(u_j=f_j(p_j)\), iterate
\[
 u_i\longmapsto -c_i-\sum_{j\ne i}g_{ij}(u_j).
\]
The vector of changes is bounded entrywise by \(H^0(D^0)^{-1}\) applied to the vector of input changes. This nonnegative matrix is similar to \((D^0)^{-1/2}H^0(D^0)^{-1/2}\). Its spectral radius is less than one by the quadratic inequality after (3), applied to absolute values of a complex eigenvector. Indeed the radius is at most \(1-m/L\) using \(D^0\preceq LI\). The vector of weights \((I-H^0(D^0)^{-1})^{-1}\mathbf1\) is positive by the convergent geometric series and gives a strict contraction in the weighted maximum norm. Any compatible equilibrium is a fixed point. The converse requires checking the images \(f_j(P_j)\), the original equations and the remaining conditions.
