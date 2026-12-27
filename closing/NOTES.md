# Numerical guide to the remaining comparison

**Nothing on this page is used in a proof.** Apart from the four integer-checked regions below, these are floating-point measurements that led to the search in this directory. They say which maps can be excluded by energy alone, how much room there is, what limits the search now, and which stronger relaxations were tried.

## One funnel, two soft directions

Of 11,860 random starts of a descent method, 11,858 ended at the candidate energy and two at the 9050 saddle. No other local minimum was seen. At the candidate the smallest Hessian eigenvalues are .0088, .0572, .700, .739, .940, 1.029 and 1.249. Reference 6066 is the centre of a shallow two-dimensional valley with a threefold symmetry of its Gram matrix. The candidate, 9050 and 429 lie around it.

Let $\rho$ be the [normalized distance](../lens/UNION.md) to the closest of the four references over **all** relabelings. Minimizing the energy with $\rho\ge\rho_0$, with relabelings added until none was violated, gave the following.

| $\rho_0$ | 1 | 1.25 | 1.5 | 2 | 2.5 | 3 |
|---|---:|---:|---:|---:|---:|---:|
| Smallest $E-U$ found | .0116 | .0157 | .0169 | .0270 | .0314 | .154 |

Every configuration outside the certified balls therefore appears to cost at least .0116, and all low-energy geometry has $\rho<3$. The proved bound is $\rho<7.885$. A relaxation can satisfy the 14 distance conditions of a map on average by mixing several labelled copies of the candidate. This is why the bound on $\rho$ improves slowly before a subdivision separates those copies.

## Energy margin of each map

The next table has the smallest $E-U$ found inside the domain of each triangulation, with the chord ranges and supporting planes imposed by penalties (residual violation below .004). The six maps excluded [earlier](../refined/README.md) calibrate the effort.

| Map | Margin | | Map | Margin |
|---:|---:|---|---:|---:|
| 60 | 0 | | 13201265 | .0169, excluded with 1,723 regions |
| 59 | .0005 | | 66 | .0171 |
| 1320 | .0024 | | 1912 | .0176 |
| 1911 | .0026 | | 2462 | .0190 |
| 57 | .0043 | | 70 | .0213 |
| 1921 | .0061 | | 13201257 | .0214 |
| 2464 | .0105 | | 73 | .0215 |
| 2450 | .0107 | | 2047 | .0218 |
| 56 | .0115 | | 13002488 | .0218, excluded with 1,858 regions |
| 55 | .0125, excluded with 987 regions | | 1922 | .0257 |
| 2028 | .0136 | | 2463, 2449 | .0277, excluded with 423 and 491 regions |
| 13002487 | .0138 | | 388 | .0293, excluded with 966 regions |

**Thirteen of the 19 maps have margin at least .0105.** This is the range in which strict energy exclusion already succeeded. Six of them have since been [excluded](README.md) with 218 to 2,072 regions, all by the energy alone. On the other six maps, 60, 59, 1320, 1911, 57 and 1921, the low energies occur inside the certified balls. There each region has to satisfy *either* $E>U$ *or* $\rho\le1$, and by the first table the relevant margin is again about .0116. Outside the balls of the 14 copies listed for a map the smallest $E-U$ found is .0116 on 60, .0147 on 59, .0200 on 1320, .0116 on 1911, .0273 on 57 and .0178 on 1921, so no copy appears to be missing from the lists.

## The regions containing the four references do close

This was the main doubt about the six central maps, where energy alone cannot finish. Start at the published region containing a reference configuration, split as the search does, and always keep the part that contains the reference. Every one of the four paths ends in a region on which the certified balls decide.

| Reference | Map | Depth | Total weight on the balls | Bound on normalized distance |
|---|---:|---:|---:|---:|
| Candidate | 60 | 58 | .0771 | .8465 |
| 9050 | 60 | 57 | .0951 | .8546 |
| 429 | 59 | 60 | .0786 | .8415 |
| 6066 | 1320 | 70 | .0507 | .7182 |

Unlike the rest of this page, these four bounds were checked by the integer verifier of [the projection comparison](../lens/UNION.md). A bound at most one gives the candidate orbit for a minimizer in that region. **They are four single regions, not covers.** Nothing follows here about the other regions of these maps, in particular those at the edges of the balls. The mean width of the 69 edge intervals is still about .40 in these regions, down from .595.

## What limits the search now

**The number of regions depends mostly on how well the bound is converged before a region is cut.** With the earlier short fits, map 1922 took 918 regions. [The search here](search/search.py) converges each bound, tries several cuts through the spread of the relaxed optimum, and starts from the whole domain of the map. It closed the same map with 218 regions, and with 209 after the change of the optimiser described below.

| Whole domain, no cut | 60 | 59 | 1911 | 1912 | 2464 | 2450 | 1320 | 56 | 66 | 1921 | 57 | 2028 | 13002487 | 1922 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Bound below $U$ by | .055 | .054 | .050 | .047 | .042 | .042 | .041 | .037 | .037 | .036 | .036 | .036 | .034 | .030 |

These bounds do not depend on the size of the balls, whose weights vanish on the whole domain. A cut gains about .004 while the gap is above .01. Below .005 it gains only .0007 to .0012 where the region touches the certified balls.

**Larger balls.** All cutoffs $\tau_P$ were multiplied by a factor. The first table has converged gaps to a leaf goal of .0023 above $U$.

| Factor | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|
| Three starting regions of map 60 | .027, .025, .022 | .026, .024, .021 | .022, .020, .019 | .012, .008, .012 |
| Edges within .1 of the candidate | .027 | .021 | .002 | closed |

The second one has the part of the dyadic measure that the previous optimiser closed in 600 processor seconds on random regions of depth 4 and 5. Over all regions tried, factor 2.48 in place of 1.6 divided the projected number of regions by about 8, in single cases by 2 to 40.

| Region | 60_0001 | 59_00001 | 1911_00001 | 1320_00001 |
|---|---:|---:|---:|---:|
| Factor 1.6 | .0001 | .0007 | .0017 | .0003 |
| Factor 2.48 | .0020 | .0027 | .0156 | .0034 |

The [completed local comparison](../bridge/cover/README.md) gives a factor above 1.924. A further step to 2.2 remains speculative. The [estimates for each map](README.md#searching-the-remaining-maps) use 1.92.

**The optimiser.** It minimizes a function of 4,041 variables by about a thousand quasi-Newton steps for each bound. A step now takes .16 ms instead of 2.1 ms on a busy machine, and locating all maxima 2 to 3 ms instead of 80 to 110 ms. The gain comes from three facts about fitted solutions. The factors of the 13 harmonic matrices have numerical ranks of about 18, 9, 6, 7, 7, 4 and at most two after that, so 81 of 312 columns suffice. A face has only four or five local maxima, so the smoothed maximum over a face needs few samples. Values on nonedges can be computed relative to the start of a fit, which permits single precision. On 130 stored regions the scores of the two versions agree within .00012. Of 5,147 regions of maps 66, 70, 73 and 2462 with a score above the goal .00035, the integer verifier rejected four.

**The integer verifier is now the slowest part**, with 7 to 12 processor seconds for a region against two or three for the search. The following design should need well below .1 seconds. It has not been written.

1. Divide the range of a side at .60, .65, …, 1.15 and at .83. On the resulting pieces every spline is a polynomial, so on a product of three pieces the function $f=\sum_j q_j(y_j)+\mu_j(y_j)s_j(y)$ of a face is smooth.
2. For a box with centre $c$ and half-widths $h$ inside such a product,
$$
 \max f\le f(c)+\sum_j|\partial_jf(c)|h_j+\sum_j\tfrac12(H_{jj})_+h_j^2+\sum_{i<j}|H_{ij}|h_ih_j ,
$$
where $H$ has bounds for the second derivatives of $f$ on the product. The second derivatives of the signed angles can be bounded once for all regions. The first ones are in [bounds.h](../cells/bounds.h).
3. The domain is $\varrho(y)\ge0$ with $\varrho=4bc-(b+c-a)^2-abc/.607^2$ in the squared sides $a,b,c$. On a box that meets the boundary replace $f$ by $f+\theta\varrho$ with a suitable $\theta\ge0$. Without this a maximum on the boundary needs a very large number of boxes.
4. Treat nonedges in the same way in one variable.
5. Process eight boxes at a time in double precision with one a-priori error bound, and compile without fast math. The Legendre polynomials are needed only at a fixed finite set of points and can come from the existing integer arithmetic. Compare all bounds on the published maps with [the integer verifier](../lens/price.cpp).

**Storage.** A region takes 6.5 kB in localID.xz. A million regions would take 6.5 GB. The new optimiser uses only 4,065 of the 9,826 stored numbers. With a fast verifier one can also store the cuts alone and let the checker repeat the fits.

**Smaller factors.** A step of .001 in the bound near the balls changes the number of regions by about a factor of two.

| Change | Gain near the balls |
|---|---|
| Two-triangle inequalities, below | .0005 and .0007 on two open regions |
| Balls in the 300 inner products from [the local theorem](../arcglobal/ENTRY.md#ball-and-tube-comparisons) in addition to the projection balls | .0004 on one open region |
| Automorphisms: order 3 on 1320 and 57, order 2 on 59 and 1911 | at most a factor equal to the order |

## A stronger inequality from exact angle closure

At every vertex the signed angles satisfy $\sum(s_j+s_k)=2\pi$. The present bound uses this only through a constant multiplier, so different faces may fluctuate independently. Put $v=(1,\ t_e-c_e,\ s_{f,r}-s^\circ_{f,r})$ with 69 edge products and 138 face angles, centred at numbers with exact vertex sums. Let $G$ have the 25 vertex sums as columns, so $G^Tv=0$.

**Lemma.** Let $Q_f$ be symmetric forms in the seven entries of $v$ belonging to face $f$, and suppose $\sum_f Q_f+\tau GG^T\succeq0$ for some $\tau$. Then $\sum_f q_f(v_f)\ge0$ at every realization. Hence $q_f$ can be added to the function maximized on face $f$ in the [spline bound](../consistency/README.md).

*Proof.* $\sum_f q_f(v_f)=v^T(\sum_f Q_f+\tau GG^T)v-\tau|G^Tv|^2\ge0$ since $G^Tv=0$. $\square$

The continuous checks still have one or three variables. There is one additional positivity test of order 208. With rounded centres the loss is $\tau|G^Tv|^2$, a constant. In dual-feasible fits about the candidate on map 60 the gap below $U$ changed as follows.

| Half-width of the 69 edge intervals | .07 | .10 | .15 | .20 |
|---|---:|---:|---:|---:|
| Without the quadratic forms | .0158 | .0252 | .0429 | .0557 |
| With them | .0104 | **.0142** | .0371 | .0527 |

The forms are large away from their centre, so they help **only in narrow regions**. Used only as a finishing step with the harmonic factors fixed, it gained .003 to .006 on open regions of map 1921 and took 30 to 60 seconds on a busy machine, about the cost of splitting. On five open regions of map 1912 the same step had not converged after 35 to 50 seconds, and its estimated gain was only .0008 to .0024. The search here does not use it.

## Two triangles with a common edge

At a relaxed optimum on a wide region the mean Gram matrix is nearly of rank three and the sides hardly vary. But the inner product of the two far corners of adjacent faces lies outside the range allowed by the five sides for about 60 of the 69 pairs. Let $x_p,x_q$ be the ends of the common edge. Write the far corner of a face in the orthonormal frame along $x_p+x_q$, along $x_p-x_q$, and normal to both as $(u,v,n)$ with $n>0$ on its own side. Then $x_j\cdot x_k=u_ju_k+v_jv_k-n_jn_k$.

**Lemma.** For $\sigma=\pm1$, any $\alpha_w>0$ and any functions $\bar w_j,\bar w_k$ of the common side,
$$
 \sum_{w\in\{u,v,n\}}\Big[\tfrac{\alpha_w}2(w_j-\bar w_j)^2+\tfrac1{2\alpha_w}(w_k-\bar w_k)^2+\sigma s_w(w_j-\bar w_j)(w_k-\bar w_k)\Big]\ge0,\qquad s=(1,1,-1).
$$
*Proof.* Each bracket is half the square of $\sqrt{\alpha_w}(w_j-\bar w_j)+\sigma s_w(w_k-\bar w_k)/\sqrt{\alpha_w}$. $\square$

The products combine to $\sigma\,x_j\cdot x_k$ and terms that involve one face only. So each inequality adds a function to two faces and a multiple of $P_1$ to one nonedge. With fitted centres the gap fell by 6 to 9 percent on three wide regions and by 17 percent at half-width .1.

## Other relaxations tried

| Added constraint | Outcome |
|---|---|
| Second-order moments of all 300 products (blocks of order 301, 300 and 325) | A gain similar to the closure term with several times the work per step. On wide domains with only the harmonics it gained little. |
| Second moments of the 75 displacement coordinates in an aligned frame, linked to the products by scalar inequalities | No visible gain at half-widths .05 and .1. The cubic slack in the link exceeds the gap. |
| Pair functions on the four variables $(x_i,x_j)$ | Not converged. Independent third moments of the pairs are expected to destabilize several modes at these widths. |
| Narrow intervals on nonedges | Small gain once the angle terms are present, .040 to .036 at half-width .1. |

With the closure term and 12 soft coordinates confined to $\pm.02$, the certified gap on map 60 at half-width .1 fell to .003. The remaining slack is therefore concentrated in a few soft directions.

## Ideas that did not help

* **Reusing a certificate on another region.** None of about 150 pairs of neighbouring regions could share one.
* **Other quadratic forms in place of the projection error.** Weighting the 300 products differently, for example by the Hessian, does not separate the relaxed solutions from the balls. Their deviation from a reference is close to a real tangent displacement.
* **Removing outer parts of the edge intervals on which the current parameters already pass.** This cannot improve a converged bound on the region itself, since the relaxed optimum gives those parts no weight. The same fits with and without the cuts gave the same scores.
* **Convexity across the valley.** In the metric of the Hessian at a reference, the transverse Hessian loses positivity between distance .1 and .2, where $E-U$ is only .004 to .024.
* **Rigidity.** To first order $s_P\le3.5\sum_e(t_e-c_e)^2$ over the 69 edges at each reference. The relaxed solutions of six open regions satisfy this.
* **The second-order expansion of the energy in the inner products** about a nearby configuration, as one more valid inequality. The relaxed solutions of two open regions satisfy it too.
