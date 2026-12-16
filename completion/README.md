# Classification from just 17 matched rows

Let $P$ be one of the four [reference configurations](../tube/centers.py), in its indicated ordering. Choose the set $M$ in the [case table](check.py) for that reference and number of unmatched rows. Write $K$ for its complement. Suppose a global minimizer $X$ admits an injection of the labels in $K$ into its points such that, after one orthogonal alignment,
$$
 \sum_{j\in K}|x_j-P_j|^2\le\delta^2 .
$$
Then $X$ belongs to the candidate orbit, up to relabelling. The table gives sufficient values of $\delta$. No information on the remaining points, their matching, the triangulation or the symmetry of $X$ is needed.

| Matched labels | Unmatched | Candidate | 9050 | 429 | 6066 |
|---:|---:|---:|---:|---:|---:|
| 17 | 8 | .0400 | .0395 | .0365 | .0365 |
| 18 | 7 | .0535 | .0535 | .0480 | .0550 |
| 19 | 6 | .0608 | .0608 | .0608 | .0608 |
| 20 | 5 | .0725 | .0725 | .0655 | .0725 |

For example, omit labels **1, 5, 10, 12, 15, 17, 19, 21** of the candidate. The radius .0400 is in the joint norm of the other 17 rows. It is not a per-point tolerance. Different lines can use different subsets.

The proof uses [separation](../marked/README.md), [support](../globalplus/SUPPORT.md), the [pointwise estimates](../globalplus/RADIAL.md), the analytic [force inequality](../anchors/README.md#force-comparison) and the [full tuple radii](../softplus/README.md). Neither the particular triangulations nor the matching price certificates from the four-charge argument are needed here. Run

~~~sh
python -B completion/check.py --jobs 4
~~~

There are 16 tests. They use 878,358 rectangle visits, including internal nodes and revisits, on the sphere of a **single** unknown point. No table of floating approximations or proposed splits is part of the proof.

## 1. Recover a matching

Write $\sigma=.5838$ and $H=629/1024$. Each $P_i$, $i\in M$, has a point of $X$ within chord distance $\sqrt{2(1-.812)}<H$. The verifier checks $|P_i-P_j|>H+\delta$ for $j\in K$. Thus that point is unmatched. For an unmatched point $x$, the separation bound forces
$$
 \sum_{j\in K}(\sigma-|x-P_j|)_+^2\le\delta^2 . \tag{1}
$$
In each closed cap of radius $H$ about $P_i$, the first pass of [cover.cpp](cover.cpp) proves that no point satisfying (1) is in a second such cap. All $|M|$ support witnesses are therefore distinct and exhaust the unmatched points. Name them $x_i$ by their caps.

The same pass records an upper bound $D_i$ for each $|x_i-P_i|$. For $j\in K$ put $D_j=\delta$. We only use upper bounds, so larger feasible sets can safely be retained in any pass.

## 2. A two-variable cover

Use the exact tangent frame $A_i,B_i$ of the reference. For each of the two signs cover $[0,H]\times[-1,1]$ using the coordinates
$$
 x(d,t)=(1-d^2/2)P_i+d\sqrt{1-d^2/4}
 \left(\pm\frac{1-t^2}{1+t^2}A_i+\frac{2t}{1+t^2}B_i\right).
$$
Here $d$ is the chord to $P_i$. On a rectangle with half-widths $b_d,b_t$, upper radial endpoint $d_h$ and least absolute value $e$ of its second coordinate, all points lie within geodesic distance
$$
 \rho=\sqrt{(1.056 b_d)^2+(2d_h b_t/(1+e^2))^2}
$$
of its center $Y$. Integrate the speed along the segment from the midpoint in parameter space. The coordinate directions are orthogonal with speeds $(1-d^2/4)^{-1/2}$ and $2d\sqrt{1-d^2/4}/(1+t^2)$.

Put $r_j=|Y-P_j|$. A lower bound in (1) uses $r_j+\rho$ instead of $|x-P_j|$. For disjointness the verifier requires $r_j-\rho>H$ for all other omitted labels, or bisects further. This disjointness check includes the part already within the radius obtained from a previous azimuth. It is only in the later force steps that the verifier can skip such a part.

## 3. Force at the test center

Fix $i$ and use a later rectangle with $\rho\le1/30$ and $r_j-\rho\ge1/3$ for all $j\ne i$. For unit $Y$ let $f_Y(p)=(I-YY^T)p/|Y-p|^3$. By stationarity and the following derivative estimate,
$$
 \left\|\sum_{j\ne i}f_Y(x_j)\right\|\le (25+161\rho)\rho .\tag{2}
$$
In fact the spherical Hessian for the moving point, evaluated at $x_i$, has operator norm below 25. On the arc to $Y$ each chord $l$ stays above .94 times its initial length. For one term $F(x)=1/|x-x_j|$, a parallel unit tangent $w$ and the unit velocity $v$, differentiate the spherical Hessian
$$
 D^2F[w,w]-DF[x] .
$$
Use $w'=-(v\cdot w)x$, $D^2F[x,w]=-(3/2)DF[w]$ and $|D^3F[v,w,w]|\le6/l^4$ from the [derivative calculation](../stiffness/README.md#2-controlling-the-third-derivatives). The derivative has magnitude at most $6/l^4+3.5/l^2$. The row bounds yield $6(31.2)/.94^4+3.5(19.6)/.94^2<322$. Twice integrating along the arc gives (2).

## 4. How much the other points can change this force

Define
$$
 g=\sum_{j\ne i}f_Y(P_j),\qquad u=g/|g|
$$
when $g\ne0$. Let $q_j$ be a positive lower bound for $|Y-x_j|$. The verifier uses the maximum of $\sigma-\rho$ and
$$
 r_j\sqrt{1-D_j^2/4}-D_j\sqrt{1-r_j^2/4}.
$$
The second bound follows by subtracting half-angles and is increasing in $r_j$. Use $Q_j=\min(2,r_j+D_j)$ for the upper bound. The change in force per unit of chord displacement is at most
$$
 c_j=\frac{\min(2.178,r_j+q_j)}{r_j^2 q_j^2}.
$$
For the first numerator use [the force inequality](../anchors/README.md#force-comparison). For the second, project the difference of the vectors $(p-Y)/|p-Y|^3$ onto the tangent plane. The radial length ratio before projection is $(r+s)/(rs)^2$ at radii $r,s$ and the azimuthal ratio is $(rs)^{-3/2}$. Both are bounded by the first of these two ratios, decreasing in each radius.

For $j\in M$ other than $i$, put $a_j=u\cdot P_j$. Since $P_j\cdot(x_j-P_j)=-|x_j-P_j|^2/2$,
$$
 u\cdot x_j\ge b_j=a_j-D_j\sqrt{1-a_j^2}-D_j^2(a_j)_+/2 .
$$
Thus the loss of projected force from that point is at most
$$
 \min\left(D_j c_j,\ \frac{a_j}{r_j^3}-\frac{b_j}{s_j^3}\right),\qquad
 s_j=\begin{cases}q_j&b_j<0,\\ Q_j&b_j\ge0.\end{cases}
$$
The program uses the lower endpoint of $b_j$ for the sign choice.

For the matched points the combined projected loss is at most the smaller of
$$
 \delta\sqrt{\sum_{j\in K}c_j^2},\qquad
 \delta\sqrt{\sum_{j\in K}\frac{1+3a_j^2/r_j^2}{r_j^6}}+
 3\delta^2\max_{j\in K}(r_j-\delta)^{-4}.
$$
The first bound uses Cauchy–Schwarz. For the second take the ambient Taylor expansion of $\phi(p)=u\cdot(p-Y)/|p-Y|^3$. Its gradient norm at $P_j$ is $\sqrt{1+3a_j^2/r_j^2}/r_j^3$. The second derivative on the straight chord is bounded by $6/(r_j-\delta)^4$, by the same reciprocal-distance third derivative bound. Sum the linear and quadratic terms using the joint norm hypothesis.

Reject a rectangle if $|g|$ exceeds the sum of (2) and these loss bounds. Otherwise subdivide or count the whole remaining radial extent as possible. A small or unresolved $|g|$ can never cause a rejection.

## 5. Iteration and arithmetic

For each label sweep the two parameter domains with its current $D_i$. Keep the maximum remaining radial endpoint, clipped to $D_i$. The force pass may use an initial nonnegative upper envelope for small distances and skip rectangles wholly below the maximum already retained. These shortcuts can only enlarge the returned bound. On every pass update each $D_i$ in turn, using the other valid upper bounds. Stop once
$$
 \delta^2+\sum_{i\in M}D_i^2
$$
is strictly below the square of the corresponding full aligned radius. At this point the [two-coordinate local comparison](../softplus/README.md) applies. It allows the candidate orbit around each of the four references.

[check.py](check.py) encloses each exact frame component between integer multiples of $2^{-42}$ with Arb. The [integer interval arithmetic](../cells/enclose.h) rounds products, divisions and square roots outwards. Rectangle endpoints are integers at the same scale. The splitting cut can be either rounded midpoint, since the two children include the cut. Center values and half-widths use interval division by two. The printed decimals play no role in the test.

## Entry using only the retained dot products

The conclusion also holds if the Euclidean discrepancy of the **unordered** dot products among the retained labels is below $(2-\delta/2)\delta$. The code verifies $P_K^TP_K\succ4 I$. To see the implication, align the two retained matrices by orthogonal Procrustes so $C=P_K^T X_K$ is positive semidefinite. Set $A=P_K^TP_K$, $B=X_K^TX_K$, $R=(A+B)/2-C\succeq0$, $D=\|X_K-P_K\|_F$. The square of the ordered Gram discrepancy is
$$
 \tfrac12\|A-B\|_F^2+2\operatorname{tr}\big(R((A+B)/2+C)\big),\qquad 2\operatorname{tr}R=D^2 .
$$
Initially $(A+B)/2+C\succeq 2I$, giving $D$ no larger than the unordered discrepancy. This puts $D<2$. Now $B\succeq(2-D)^2I$ and $R\preceq(D^2/2)I$, so $(A+B)/2+C=A+B-R\succeq2(2-D/2)^2I$. The unordered discrepancy is at least $(2-D/2)D$, an increasing function up to 2. The asserted bound follows.
