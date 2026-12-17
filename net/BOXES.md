# A rigidity estimate for the measured lengths

Use one of the [22 oriented reconstructions](README.md) and one of the four references. Put the candidate and 9050 into the template by the permutation for ID 60, and use the permutations for IDs 59 and 1320 for 429 and 6066 respectively. Let $P$ denote the 21 retained reference rows in this labeling. If each of the 39 measured lengths differs from its reference length by at most **.00065**, then any compatible minimizing tuple is congruent to the candidate. The four omitted points do not have to satisfy a matching score for this test.

[boxes.py](boxes.py) covers all 88 combinations. In 20 cases one measured reference length minus the tolerance exceeds the cofacial bound 1.168, excluding the entire box. In each remaining case the angular signs at the reference agree with the construction after orienting its first triangle. We prove that the retained rows must be within joint chord distance $R=.049$ of the reference after an optimal alignment. The [partial matching cover](../completion/README.md) with the actual four omitted indices then proves the assertion. This cover is run separately for each of the eight choices and four references. It uses 293,362 rectangle visits in total.

## Continuity of the branch

Interpolate the 39 lengths by straight segments from the reference values to the proposed lengths. Throughout the path each is in $[.64,1.168]$ by the endpoint checks. For any triangle in that box its Gram determinant is above .036. Indeed, the determinant is separately concave in the three dot products and the verifier checks the eight corners. Every oriented attachment is therefore continuous and produces a unit vector throughout the interpolation. It is harmless if the intermediate tuples have different hulls or fail stationarity. The minimum joint distance $D$ after alignment varies continuously by compactness of the orthogonal group. It starts at zero.

## A square system and a quadratic remainder

Choose an optimal alignment at any point on the path and put $u_i=x_i-p_i$, so $D^2=\sum|u_i|^2$. For each of the 39 edges let $h_e=(r_e(X)^2-r_e(P)^2)/2$. The linear system used by the checker is the matrix $L$ on the 63 ambient displacement coordinates with rows
$$
 (p_i-p_j)\cdot(u_i-u_j),\qquad p_i\cdot u_i,\qquad
 \sum_i p_i\times u_i .
$$
There are 39, 21 and 3 rows respectively. The last three vanish by optimal alignment. The other right sides are $h_e-|u_i-u_j|^2/2$ and $-|u_i|^2/2$. The inverse is computed by outward ball arithmetic. Write $V,W$ for its first 39 and next 21 columns, $B$ for the unsigned edge-by-vertex incidence matrix and $M=(W+VB)/2$. With $G=uu^T$ on 21 labels this gives the exact equation
$$
 u=Vh-M\,\operatorname{diag}G+V(G_{ij})_{ij\in E}.
$$
Vectorize the left side in row order.

Let $w=.00065$ and $y_e=r_e(P)+w/2$. We have $|h_e|\le w y_e$. The verifier bounds $\|Vh\|\le gw$ by finding positive weights $d_e$ with
$$
 \operatorname{diag}(d)-\operatorname{diag}(y)V^TV\operatorname{diag}(y)\succ0,
 \qquad g=\sqrt{\sum d_e}.
$$
The numerical proposal is immaterial to this verified matrix inequality.

For the nonlinear part it suffices to bound the norm of the linear map $G\mapsto M\operatorname{diag}G-V(G_{ij})_{ij\in E}$ on $G=zz^T$ by $\kappa\|z\|^2$. Decompose the general $G$ into the outer products of the three coordinate columns of $u$ and use the triangle inequality. Define vector columns $C_{ii}=M_i,\ C_{ij}=C_{ji}=-V_{ij}/2$ for the measured edges, and zero otherwise. Here $V_{ij}$ denotes one whole column. For a rank-one input the squared norm equals the quartic with coefficients $C_{ab}\cdot C_{cd}$ summed over all ordered indices, multiplying $z_a z_b z_c z_d$. The same quartic is obtained with
$$
 T_{ab,cd}=\tfrac12(C_{ac}\cdot C_{bd}+C_{ad}\cdot C_{bc}).
$$
This is a permutation of indices in each sum. Compress to $a\le b,\ c\le d$ using weights $\sqrt{2-\delta_{ab}}$ and $\sqrt{2-\delta_{cd}}$ on the two slots. The monomial vector with entries $\sqrt{2-\delta_{ab}}z_a z_b$ has squared norm $\|z\|^4$. Positive definiteness of $\kappa^2 I$ minus the resulting matrix of order 231 proves the claim. The check uses the [residual test](../contraction/kernel.py) for both matrix inequalities.

We conclude that $D\le gw+\kappa D^2$. Every one of the 68 systems passes $gw+\kappa R^2<R$. By continuity the joint distance never reaches $R$ along the path. Only the endpoint needs the assumptions of the partial matching cover.
