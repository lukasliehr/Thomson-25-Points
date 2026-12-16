# Two distinguished edges

The [25 necessary triangulations](../remaining/left.txt) admit a common reduction to 40 real shape coordinates. The first ingredient is the existence of two disjoint edges suitable for the [inverse estimate](INVERSE.md). This is an existence result for a pair chosen separately in each realization. No symmetry of the minimizing set is required.

Write $r_i$ for the lengths of two disjoint edges $a_i p_i$, $i=1,2$, and $s_1=|a_1-p_2|$, $s_2=|a_2-p_1|$ for the cross chords. Define
$$
 h(s)=4/s^4-1/(2s^2),\quad A=(r_1^3+r_2^3)/2,\quad H=(h(s_1)+h(s_2))/2 .
$$
**Every minimizing realization has a choice of these labels with**
$$
 A+.315(H-1/8)<.45.\tag{1}
$$
In addition, the labels can be chosen with $|p_1-p_2|>1.15$.

## Price proof

Run `python -B double/check.py --jobs 4` after the verified list of 25 maps. The [data](pairs.xz) give a list of quadruples, a multiplier $\beta>0$ and a labelled harmonic witness for each map. Each ordered record is $a_1,p_1,p_2,a_2$. The verifier checks the four labels are distinct, both short-chord positions are edges and both cross positions are nonedges of that map.

Let $F$ be the average over the given list of the four-term sum
$$
 w(r_1)+w(r_2)+v(s_1)+v(s_2),\quad
 w(r)=\min(.77,r^3),\quad
 v(s)=\min(.58,.315(h(s)-1/8)).
$$
The [integer verifier](price.cpp) uses the [labelled harmonic and angular estimate](../consistency/README.md) to prove
$$
 E-\beta F+.90\beta > 243.8127603 .
$$
Indeed, the frequency of each pair times $\beta$ multiplies the indicated function, which is **added** to the per-pair upper price before it is subtracted from the energy lower bound. The multiplier is in thousandths. Each midpoint value is an interval minimum with the cap. On a segment meeting the cap the derivative interval contains zero and the whole derivative of the smooth piece on that segment. The two derivatives are $3r^2$ and $.315(r^{-3}-16r^{-5})$. The resulting interval test covers the breakpoints by continuity. The original upper price checks, matrix scale and exponent-42 lower bounds apply unchanged.

At a minimizer $E<243.8127603$, so $F<.90$ and some listed quadruple has sum below .90. A short contribution attaining its cap would already give at least $.77+.58^3>.90$. A cross contribution attaining its cap would give at least $.58+2(.58)^3>.90$. These use separation and $h(s)\ge1/8$ for $s\le2$. Thus the caps are inactive on that quadruple, giving (1).

## Choosing which two points to delete

The parallelogram identity gives
$$
 \max(|p_1-p_2|^2,|a_1-a_2|^2)\ \ge\
 (s_1^2+s_2^2)/2-(r_1^2+r_2^2)/2 .
$$
This follows by bounding the absolute difference of the two sums of squared lengths by $2r_1r_2$. Interchange the two ends of both edges at once so the larger chord joins the $p_i$. This preserves (1).

The function $y\mapsto 4/y^2-1/(2y)$ is decreasing and convex for $0<y\le4$. Hence an upper bound on $H$ gives a lower bound on $(s_1^2+s_2^2)/2$, and $(r_1^2+r_2^2)/2\le A^{2/3}$. If $H\le.6$ these bounds are respectively $2.1$ from below and $.59$ from above. Otherwise $A<.45-.315(.6-1/8)$, so the latter upper bound improves to $.45$. Also $H\le1/8+(.45-.58^3)/.315$ by (1), giving the former lower bound 1.8. Both cases give $|p_1-p_2|>1.15$. [The scalar verifier](inverse.py) checks these comparisons.

## Interval reconstruction in this chart

This chart is an alternative to the [39 real variables without a boost](../anchors/README.md). After the [centroid and inertia estimates](../metricplus/README.md), the [uniform pole estimates](../globalplus/RADIAL.md), [curvature proof](../globalplus/CURVATURE.md), [one-charge boost calculation](../center/OMIT.md) and [chart stopping tests](../chartplus/BOXES.md), run

~~~sh
python -B double/check.py --jobs 4
python -B double/inverse.py
python -B double/box.py
~~~

[The inverse proof](INVERSE.md) uses trial completions satisfying two exact tangential equations. Here is how [box.py](box.py) certifies their existence on a full coordinate box. For a fixed retained tuple, define a map by solving for each missing point from the force at its anchor with the *other* missing point held at its input value. If $S$ denotes the force contribution excluding the point to solve for, this equation has the unit solution
$$
 r^2=\frac{2}{1/4+\sqrt{1/16+4|S|^2}},
 \qquad p=(1-r^2/2)a-r^3 S .
$$
Use exact unit proposals $p_i^0$ and positive radii $w_i$ in chord distance. If $j\ne i$, set $b_i=h(|a_i-p_j^0|-w_j)$ using a positive argument. By the upper inequality (4) the input variation changes $S$ by at most $b_i w_j$. Use the resulting lower bound for $|S|$ to get an upper bound $R_i<1$ on $r$. Then the lower inequality (4) bounds the Lipschitz constant of this row by $R_i^3 b_i$. The checker requires
$$
 \big|p_i(p_j^0)-p_i^0\big|+R_i^3 b_i w_j<w_i
$$
for both rows. The map is a contraction of the closed product in the maximum of the two chord distances divided by their radii, giving the required exact trials. All interval evaluations are uniform over the chosen retained coordinates.

The code checks the full list of trial guards, using positive pivots for the two matrix inequalities. In the notation of the inverse proof one may take $\rho=\|g(X_{\rm trial})\|/21$. A retained pair moves in length by at most $2\rho$. Any other pair moves by at most $15\rho$, since the **sum** of both midpoint displacements is bounded by $12.8\rho$ and the two boost arcs contribute at most $2\rho$. A failed trial is inconclusive.

The four examples use the matching in LABELS, putting the first anchor at zero, label 0 at one and the second anchor at infinity. Uniform half-width $3\cdot10^{-6}$ in the 40 real inputs and both $w_i=.0006$ give the corresponding Gram stopping tests. These particular normalizations are for the examples only.
