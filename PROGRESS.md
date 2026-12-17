# What the local calculation proves

> **Earlier checkpoint.** For the latest counts, bounds and open cases, see the [research handoff](HANDOFF.md). The [69-map theorem](RESULTS.md) is an intermediate stage. The mathematical arguments leading to the 1,038-map checkpoint remain in use.

For 25 points on the unit sphere, denote by $E$ the sum of the 300 reciprocal chords. Existence of a minimizer follows by compactness, with energy tending to infinity at collision. No symmetry of a minimizer is assumed. The [local certificate](local/README.md) supplies a feasible upper bound $U=243.812760299$ and a strict local minimum of energy
$$243.81276029876573686843843553107353839662\ldots .$$
All the decimals used as proof thresholds are rationals. A lower bound of 243.8127603 or greater suffices to contradict $E\le U$.

**The finite reduction is complete, subject to the mathematical arguments, the stated plantri dependency and the supplied checks. The global optimality proof is incomplete.** After all exclusions every triangulation of a global minimizer must be isomorphic, with a possible reversal of orientation, to one of 1,038 listed triangulations. The remaining obligation concerns their continuous realizations. A single realization with a flat face can have several triangulations. No assumption of generic position is used.

## Geometry before large-scale enumeration

The initial [analytic route](ROUTE.md#what-carried-over-from-15-and-16) explains the use of stationarity, positive kernels, local configurations and planarity in the earlier proofs. The key change for 25 points is to keep a full triangulation even when some of its edges are too long to be contacts. A plane triangulation supplies 46 triangles, consistent orientation, and exact angular closure at 25 vertices. All of these still work at a flat diagonal.

1. [Marked-point](marked/README.md) and [supporting-plane](marked/EDGE_BOUND.md) arguments force separation above .5838, exposure of every pair at chord at most .925 and a cofacial upper bound of 1.175. The support function exceeds .795, and chords at graph distances at least 3, 4 and 5 exceed 1.20, 1.50 and 1.75, respectively, by [joint bounds](joint/README.md).
2. The [three empty caps](valence/README.md), [fan tests](fan/README.md), [short separators](separators/README.md) and [two-ring identity](census/README.md) give the input for the generator. They require no large database of triangulations.
3. Independently of the enumeration, the [short graph theorem](link/README.md) says the graph of chords strictly shorter than .925 is two-connected with at most one vertex of degree two. Each face has at most eight sides and the sum of positive excesses over four sides is at most four. If $m$ edges are omitted and $j$ counts pairs of omitted edges in common triangles, then $j\le4$ and $m+j\le13$. Six integer arrays suffice. Their checks use 70,092 terminal boxes in total.

## Finite accounting

The [enumeration notes](engine/README.md) give the coverage and pruning arguments. Plantri's published [guide](https://users.cecs.anu.edu.au/~bdm/plantri/plantri-guide.txt) gives 142,205,424,580 unlabelled four-connected triangulations up to reflection before our restrictions. **This is a reference count.** The current generator removes prefixes before expanding them, so its first terminal counter is much smaller.

| Census stage | With a four | Without a four | Combined |
|---|---:|---:|---:|
| Terminal calls after generation pruning | 1,307,653,702 | 23,384 | 1,307,677,086 |
| Degree at most eight and independent fours | 1,307,653,702 | 20,352 | 1,307,674,054 |
| Quadrilateral test | 913,390,332 | 20,352 | 913,410,684 |
| Pentagon test and input to table pricing | 345,336,554 | 16,286 | 345,352,840 |
| After the two universal tables | 38,301 | 3,008 | 41,309 |
| After additional labeling witnesses | 9,931 | 1,458 | 11,389 |
| After all supplied exclusions | 832 | 206 | **1,038** |

The core economy is [two small integer tables](bulk/README.md). In a triangle remember a color at each corner and the color at the opposite vertex across its facing edge. The nine corner states give only 165 sorted triples. A signed cubic of the common length cancels between two adjacent faces, allowing useful price transfers. Check the continuous inequalities once on 461,728 and 449,014 terminal boxes, respectively. Then each proposed coloring requires 25 vertex terms, 46 face terms and a constant. The first table excludes 345,249,142 maps and the second a further 62,389. Their JSON files together occupy 5,568 bytes. The [third table](stronger/README.md) has positive matrix coefficients and a further set of independently verified assignments.

[All 513 census parts](run/census.json) are present. The replay compares total counts, degree histograms, rejection counts and SHA-256 digests of the surviving cyclic words. The [generation log](run/census-progress.txt) records every completed part. Rebuilding the scanner with the checked tables yielded the same executable hash. Fresh runs reproduced all 3,008 words in the high branch, all 2,275 words of residue 132 and the empty output of residue 498. Three additional unpriced samples matched after canonical relabeling with early pruning disabled. The sample checks supplement the pruning proof.

### From 11,389 to 1,038

**Without a four.** From 1,458 remove 50 checked matches in the [degree-5/6 catalog](graphs/fullerenes.txt), 319 medium matrix bounds, 832 wider ones, 23 refined ones, 19 [adaptive](cells/README.md) whole-graph bounds and nine further degree-5/6 cases. This leaves [206](run/high_left.txt). Among 116 maps having degrees only five and six, 75 have fixed-grid proofs and nine have adaptive proofs. The other 32 are in the residual list. The [permutation file](fast/mapping.csv) distinguishes the two index systems.

**With a four.** From 9,931 the medium, wide and additional wide passes leave 8,559, 2,226 and 1,151 in succession. Four [exceptional cases](run/exceptional.log) require nine leaves in total. This alone leaves 1,147 in this branch and 1,353 in the two branches together. [The resulting structural theorem](run/core.log) is already available here. Further matrix and adaptive passes remove respectively 210 and 106 of the 1,151, one of these 316 overlapping the four exceptional cases. The union removes 319, leaving [832](run/mixed_left.txt). All counts are computed by exact word and ID joins.

The [high replay](run/high-replay.log) and [mixed replay](run/mixed-replay.log) rechecked the numerical certificates from their stored payloads against the generated graphs. The [combined tally](run/account.log) checks the union and the actual lists. A separate [isomorphism audit](run/audit.log) confirms that the 1,038 remaining words are distinct even up to reflection. No graph is dropped on a numerical fit, timeout or failed interval computation.

## Structural theorem after the graph tests

[The finite checker](engine/invariants.py) computes graph distances by breadth-first search in every surviving word, including the 1,353-case intermediate list. The following hold in every triangulation of any minimizer.

* Every degree is 4, 5, 6 or 7. There are at most three fours and at most three sevens. Each four has at most one neighbor of degree five. Writing $a=n_4$ and $b=n_7$, Euler gives $n_5=12-2a+b$, $n_6=13+a-2b$.
* The diameter is **exactly four**. Every vertex has between seven and eleven vertices at distance two, six to ten at distance three, and zero to five at distance four.

The final list contains the following numbers by $(a,b)$.

| Fours versus sevens | 0 | 1 | 2 | 3 |
|---:|---:|---:|---:|---:|
| 0 | 32 | 122 | 51 | 1 |
| 1 | 95 | 290 | 173 | 4 |
| 2 | 28 | 100 | 94 | 13 |
| 3 | 2 | 9 | 20 | 4 |

The stricter degree and distance conclusions are **outputs** of the exclusion proof. Imposing them upstream while dropping their justification would be circular.

## Why the central region is difficult

In the degree-5/6 numbering, [430](alternatives/README.md) is the same cyclic word as high-branch index 60. Both the minimum and saddle 9050 have this triangulation. Their energies differ by about .00010667546. The exceptional edges are $(22,23)$ and $(3,11)$, respectively. Even complete knowledge of the unlabelled triangulation cannot separate the orbits.

* [The contraction proof](contraction/README.md) accepts all 69 chord errors at most .010 around either center. For a stationary tuple .013 suffices. Subtracting one fifth of the radial derivative at a stationary point cancels the entire term of degree five. The proof bounds the remaining tail and certifies positivity using interval residuals of matrices of order 1,275. These tests are sufficient, and they make no assumption that a comparison configuration has the candidate symmetry.
* [Five verified outer slabs](cells/README.md#certified-partial-restrictions-on-430) leave $r_{0,1}<1.010$, $.610<r_{3,11}<1.150$ and $.610<r_{0,6}<1.150$. The [joint error calculation](patterns/README.md) gives $\sum_{ij\in E}(x_i\cdot x_j-P_i\cdot P_j)^2<.514316$ relative to the candidate center. This leaves a substantial gap to the entry tests. For scale, a sum at most .000067 would by itself imply the stationary entry test since $|r-r_0|=2|t-t_0|/(r+r_0)$ and $r+r_0>.5838+.6776$.
* The four [central probes](cells/branches430.txt) still have negative sampled scores. Even the [nested diagnostic](cells/path430.txt) after 69 splits along the reference branch had a sampled deficit near .0173. These diagnostics give no rigorous lower bound on the number of cells. They prevent using the successful three- to nineteen-leaf exclusions as a forecast for the last cases.

## Local cost and the one-day target

The census on a shared Intel Xeon W-2295 with 18 physical cores and 36 logical CPUs used 12 local workers. It took **3,339.78 elapsed seconds** (55 min 39.78 s) and **22,720.21 summed process CPU seconds** (6.31 CPU hours). This measures generation plus the first two table tests. A repeat verification of the later high and mixed proofs in separate simultaneous processes took **319.01 s** with five workers and **493.73 s** with eight, respectively. The structural checks took 398.00 seconds in a separate run. The [timings](run/timing.txt) are from distinct phases. They exclude discovery and do not constitute a single timed run of the full launcher. Full generation was run once, with separate replay of the parts and selected regeneration checks. All computation was local.

A useful budget calculation is to reserve two wall hours for the existing reduction and other overhead. With a further 22 hours, 12 fully utilized cores would provide about 916 CPU seconds per open graph. At the observed census utilization of 6.8 effective cores the corresponding figure is 519 seconds. At five CPU seconds per adaptive leaf that is of order 100 leaves per graph on average, **before** paying for any search or for unusually expensive leaf checks. The last few maps are likely to consume a disproportionate share. This is a design constraint for the next method, not a one-day completion estimate.

## The next experiment that could change the budget

A blind independent tree on each of 69 edges has poor prospects. I would test equilibrium **inside** the graph bound, then use the same local tests near different triangulations of a nearly flat face. Here are specific priorities and a way to include arbitrary equilibrium multipliers while retaining only one- and three-variable continuous checks.

### Priorities from coordinate trials

I ran [one diagnostic fit](patterns/diagnose.py) on each residual word. The [full table](patterns/trials.csv) is reproducible with `python -B patterns/diagnose.py 4` in the optional search environment. First fit the points with a penalty on wrongly oriented adjacent tetrahedra, then release the penalty. Some positive volume violations remain, so even the first fit need not realize the prescribed graph. The second may change graphs. Neither is used to prove an exclusion or make a claim about a basin of attraction.

| Branch and index | Earlier catalog | Trial energy before release | Role in the next test |
|---|---:|---:|---|
| High 60 | 430 | 243.812760299 | Must localize both types of flattening |
| High 59 | 429 | 243.813702804 | First noncandidate to close, with an index-one saddle |
| High 1911 | 8400 | 243.815344404 | Check overlap with the 429 neighborhood across a change of diagonal |
| High 1320 | 6066 | 243.815371015 | Two negative directions at the certified competitor |
| High 57 | 427 | 243.817024074 | Second test of transport across a flip |
| High 1921 | 8410 | 243.818845767 | Test a match to the candidate after release |
| Mixed 13002487 | — | 243.826554607 | Lowest observed trial with a four |

Of 1,038 trials, 1,029 had at least one signed volume above $-.0002$. With the penalty removed, 973 attained an energy rounding to 243.8127603 at seven decimal places. This suggests sharing **oriented geometric regions** across graphs. Energy agreement alone never supplies a matching. To reuse a local test, record a permutation, verify the required metric inequalities on the entire current region and allow both orientations. A flip across a coplanar quadrilateral may change the triangulation used to price a region. The [coordinate endpoint identity](alternatives/README.md) and [contraction tests](contraction/README.md) can still accept it regardless of the graph.

### Compressing equilibrium into prices on pairs and faces

The following is a proposed enhancement. The algebra is exact. Its numerical strength on the hard cases has not been established.

For $t_{ij}=x_i\cdot x_j$, $t_{ii}=1$, put $a_{ij}=r_{ij}^{-3}$ and $b_{ij}=r_{ij}^{-1}$ for distinct indices. The tangent equilibrium at $i$ is $\sum_{j\ne i} a_{ij}(x_j-t_{ij}x_i)=0$. Dot it with $\sum_k w_{ik}x_k$, where the $w_{ik}$ are any fixed real numbers. Use $a_{ij}t_{ij}=a_{ij}-b_{ij}/2$. On summing over $i$ this gives
$$
0=\sum_{i,j\ne i,k} w_{ik}
 \big[a_{ij}(t_{jk}-t_{ik})+\tfrac12 b_{ij}t_{ik}\big].
$$
The sum includes $k=j$. No approximation to an inverse power is required.

Stack the three scalar functions $(a,b,t)$ of each of the 300 unordered pairs in a vector and subtract arbitrary fixed centers. Call the resulting vector $z$. The right side has form $C+L^Tz+z^TMz$ with a symmetric constant matrix of order 900. For a graph or cell, seek a symmetric $B$ such that

1. $B-M\succeq0$.
2. A nonzero entry of $B$ couples only functions of a single pair or functions of two sides of the same triangular face.

Then, at every stationary tuple,
$$ E\ \ge\ E-C-L^T z-z^T Bz. $$
The right side splits into univariate pair and trivariate face terms. A simple initial $B$ retains all allowed entries of $M$. For each forbidden entry $M_{ab}$, $a<b$, zero that pair of symmetric entries and add $|M_{ab}|u$ and $|M_{ab}|/u$ to the corresponding diagonal entries for any rational $u>0$. Each change is positive semidefinite by a two-variable square. Allowing a general positive residual can improve the bound. Certify the residual by an exact factor or directed matrix check, and clear positive powers of chords in the continuous tests. Recenter after a split. This gives one way to add information that is currently lost between the global pricing stage and the local stationary argument.

### Acceptance test for a new method

1. Use 429, 8400 and 430 as the first tests. On 430 cover **both** sides of each of the two .925 comparisons in [the branch experiment](ROUTE.md#1-force-the-two-weak-edges-on-triangulation-430-into-separate-branches). Use closed overlaps. Check coverage with the integer verifier. A diagnostic path that follows only the reference child cannot close its siblings.
2. Use [the edge-state dynamic program](patterns/README.md) as the inner maximization when selecting the new coefficients. The tested join order uses at most 15 binary variables at one time on the entire residual list. This permits globally consistent short/long choices within a bound. The cost of the new continuous estimates and the resulting number of further splits remain unmeasured.
3. Before scaling, require a complete checked noncandidate near the minimum and coverage of the candidate graph through the two stopping tests or strict exclusions. Measure wall time, process CPU, largest tree, residual width and stored bytes. Only then extrapolate to the remaining list. If these tests fail, spend effort on improving the force or hinge inequalities before allocating more processors.

A completed proof needs an exhaustive terminal cover of every one of the listed domains. No data here imply that the remaining cases are equally hard, or that a one-day run will finish them.
