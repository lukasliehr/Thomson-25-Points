# Numerical guide to the remaining comparison

**Nothing on this page is used in a proof.** Apart from the four integer-checked regions below, these are floating-point measurements that led to the search in this directory. They say which maps can be excluded by energy alone, how much room there is, and which stronger relaxations were tried.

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

**Thirteen of the 19 maps have margin at least .0105.** This is the range in which strict energy exclusion already succeeded. Maps 1922, 2047 and 13201257 have since been [excluded](README.md) with 218, 1,660 and 1,479 regions. On the other six the low energies occur inside the certified balls. There each region has to satisfy *either* $E>U$ *or* $\rho\le1$, and by the first table the relevant margin is again about .0116. Outside the balls of the 14 copies listed for a map the smallest $E-U$ found is .0116 on 60, .0147 on 59, .0200 on 1320, .0116 on 1911, .0273 on 57 and .0178 on 1921, so no copy appears to be missing from the lists.

## The regions containing the four references do close

This was the main doubt about the six central maps, where energy alone cannot finish. Start at the published region containing a reference configuration, split as the search does, and always keep the part that contains the reference. Every one of the four paths ends in a region on which the certified balls decide.

| Reference | Map | Depth | Total weight on the balls | Bound on normalized distance |
|---|---:|---:|---:|---:|
| Candidate | 60 | 58 | .0771 | .8465 |
| 9050 | 60 | 57 | .0951 | .8546 |
| 429 | 59 | 60 | .0786 | .8415 |
| 6066 | 1320 | 70 | .0507 | .7182 |

Unlike the rest of this page, these four bounds were checked by the integer verifier of [the projection comparison](../lens/UNION.md). A bound at most one gives the candidate orbit for a minimizer in that region. **They are four single regions, not covers.** Nothing follows here about the other regions of these maps, in particular those at the edges of the balls. The mean width of the 69 edge intervals is still about .40 in these regions, down from .595.

## Size of the search

**The number of regions depends mostly on how well the bound is converged before a region is cut.** With the earlier short fits, map 1922 took 918 regions. [The search here](search/search.py) converges each bound, tries several cuts through the spread of the relaxed optimum, and starts from the whole domain of the map. It closed the same map with 218 regions.

| Whole domain, no cut | 60 | 59 | 1911 | 1320 | 57 | 1921 | 1922 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Bound below $U$ by | .054 | .053 | .049 | .040 | .035 | .036 | .030 |

Scores are now maxima refined off the grid. On the 218 regions they separated the five that the integer verifier rejected (at most .00019) from all others (at least .00025). The earlier sampled scores were too large by .0013 at the median and .0019 at worst.

**The six central maps are still far too large for this search.** A cut gains about .004 while the gap is above .01, but only .0007 to .0012 below .005, where the region touches the certified balls. Twelve regions chosen at random at depth 2 to 9 closed only 18 to 56 pieces each in about seven CPU minutes, at most one percent of the dyadic measure in the six runs that reported it. Map 60 alone would probably take several hundred thousand regions or more. At these rates an improvement $\delta$ of the bound near the balls divides the number of regions by about $2^{\delta/.0009}$, so small constant gains matter.

| Change | Gain near the balls |
|---|---|
| Two-triangle inequalities, below | .0005 and .0007 on two open regions |
| Balls in the 300 inner products from [the local theorem](../arcglobal/ENTRY.md#ball-and-tube-comparisons) in addition to the projection balls | .0004 on one open region |
| Certified radius .38 in place of .35 in the local proof | estimated .002 where the ball weights are near .1 |
| Automorphisms: order 3 on 1320 and 57, order 2 on 59 and 1911 | at most a factor equal to the order |

For the third line, the centred matrix comparison of the local proof at the candidate still verifies at radius .37 and .38. At .39 the proposal stalls at a negative eigenvalue. The cover of the weak plane has not been attempted at a larger radius.

Larger balls would change the picture. The next table multiplies all cutoffs $\tau_P$ by a factor and gives the converged gap to a leaf goal of .0023 above $U$.

| Factor | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|
| Three starting regions of map 60 | .027, .025, .022 | .026, .024, .021 | .022, .020, .019 | .012, .008, .012 |
| Edges within .1 of the candidate | .027 | .021 | .002 | closed |

With factor 3 or 4 a growth model fitted to the first levels predicts about 4,000 regions for the whole of map 60. This would leave a local problem in balls of joint radius .6 to .7, beyond the reach of the expansion used in the local proof.

## A stronger inequality from exact angle closure

At every vertex the signed angles satisfy $\sum(s_j+s_k)=2\pi$. The present bound uses this only through a constant multiplier, so different faces may fluctuate independently. Put $v=(1,\ t_e-c_e,\ s_{f,r}-s^\circ_{f,r})$ with 69 edge products and 138 face angles, centred at numbers with exact vertex sums. Let $G$ have the 25 vertex sums as columns, so $G^Tv=0$.

**Lemma.** Let $Q_f$ be symmetric forms in the seven entries of $v$ belonging to face $f$, and suppose $\sum_f Q_f+\tau GG^T\succeq0$ for some $\tau$. Then $\sum_f q_f(v_f)\ge0$ at every realization. Hence $q_f$ can be added to the function maximized on face $f$ in the [spline bound](../consistency/README.md).

*Proof.* $\sum_f q_f(v_f)=v^T(\sum_f Q_f+\tau GG^T)v-\tau|G^Tv|^2\ge0$ since $G^Tv=0$. $\square$

The continuous checks still have one or three variables. There is one additional positivity test of order 208. With rounded centres the loss is $\tau|G^Tv|^2$, a constant. In dual-feasible fits about the candidate on map 60 the gap below $U$ changed as follows.

| Half-width of the 69 edge intervals | .07 | .10 | .15 | .20 |
|---|---:|---:|---:|---:|
| Without the quadratic forms | .0158 | .0252 | .0429 | .0557 |
| With them | .0104 | **.0142** | .0371 | .0527 |

The forms are large away from their centre, so they help **only in narrow regions**. Used only as a finishing step with the harmonic factors fixed, it gained .003 to .006 on open regions of map 1921 and took 30 to 60 seconds on a busy machine, about the cost of splitting. The search here does not use it. A faster joint fit could make it worthwhile, and it would need its own directed verifier.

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

* **Removing outer parts of the edge intervals on which the current parameters already pass.** This cannot improve a converged bound on the region itself, since the relaxed optimum gives those parts no weight. The same fits with and without the cuts gave the same scores.
* **Convexity across the valley.** In the metric of the Hessian at a reference, the transverse Hessian loses positivity between distance .1 and .2, where $E-U$ is only .004 to .024.
* **Rigidity.** To first order $s_P\le3.5\sum_e(t_e-c_e)^2$ over the 69 edges at each reference. The relaxed solutions of six open regions satisfy this.
* **The second-order expansion of the energy in the inner products** about a nearby configuration, as one more valid inequality. The relaxed solutions of two open regions satisfy it too.
