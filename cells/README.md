# Adaptive exact comparisons for difficult triangulations

The [integer trees](trees.xz) prove complete exclusions for **nine additional graphs** in the [degree-5/6 list](../graphs/fullerenes.txt). None is among the 75 in [the fixed-grid calculation](../fast/README.md). Run `python3 -B cells/check.py` from the project directory on a little-endian host with GCC, C++20 and signed 128-bit integers. The check uses no solver, library for interval arithmetic or numerical callback.

| Index | Leaves | Type of coverage |
|---:|---:|---|
| 1469 | 1 | Whole graph |
| 3667 | 1 | Whole graph |
| 4554 | 1 | Whole graph |
| 6777 | 1 | Whole graph |
| 3669 | 1 | Whole graph |
| 8394 | 3 | Chord splits |
| 1577 | 10 | Chord splits |
| 1040 | 16 | Chord splits |
| 1502 | 19 | Chord splits |

An index is the name of a specific oriented adjacency table. The calculation uses the [labelled harmonic and angular inequality](../graphs/README.md) with 13 Legendre degrees and 16 factor columns. The scale of the integer factor entries, vertex and edge multipliers is $2^{22}$. Each edge has three nonnegative Delaunay coefficients and two signed price-transfer coefficients, exactly as there. This verifier uses a different, adaptive method to bound the continuous functions. It is most useful when the interpolation allowance in the faster uniform-grid verifier is too large.

## Input and cover

After LZMA decompression, the first ASCII integer is the graph count. For each graph read its integer index and an entire binary tree in preorder. A line `S e t` splits pair number $e$ at chord $t/1000$. Both closed halves must be present. A line `L k` ends in a newline immediately followed by 5,570 little-endian signed 32-bit integers. These are the $13\times25\times16$ factors, then the 25 vertex and $69\times5$ edge coefficients. The leaf tolerance is $k\cdot10^{-6}$ rounded **down** on the arithmetic grid, with 1/150 of it rounded down for nonedges. Tolerances are charged in full before the decision. Graph indices cannot repeat and the stream must end at the last leaf.

Entries 0–68 are edges in lexicographic order and the rest are the nonedges in lexicographic order. All edge intervals start at $[.58,1.175]$. The [joint inequalities](../joint/README.md) put the nonedge intervals at $[r_0,2]$ with lower endpoint $.925,1.2,1.5,1.75$ for graph distance $2,3,4,\ge5$, respectively. The checker verifies a single energy lower bound on the resulting continuous region of **each** leaf. For example, on 8394 split edge 57 at .870 and then, on the low side, edge 1 at .870. All three pieces pass with distinct multipliers.

## Directed arithmetic

[enclose.h](enclose.h) represents intervals by signed integers divided by $S=2^{42}$. Guarded endpoints have magnitude at most $2^{60}$ in integer units. Products use all four signed 128-bit endpoint products and round outwards on division by $S$. A right shift of a negative signed integer under C++20 rounds down. Division by a positive integer uses explicit floor or ceiling. Reciprocal endpoints use $S^2$ divided by the corresponding integer. A floating square root only suggests an integer starting point. The two integer comparison loops establish its floor. An inverse sine at $|x|<1$ uses

$$ t=\frac{x}{1+\sqrt{1-x^2}},\quad z=\frac{t}{1+\sqrt{1+t^2}},\quad
\arcsin x=4\arctan z. $$

The check enforces $|z|\le5/12$. The alternating series through degree 33 has remainder at most $(5/12)^{35}/35<1/S$. Use $2\pi=12\arcsin(1/2)$. In the proof program there is no reliance on a transcendental library result for a sign.

## One- and three-variable bounds

On a dyadic segment parameterized as $r=m+h t$, $-1\le t\le1$, compute the power coefficients of $P_l(1-r^2/2)$ by the Legendre recurrence. For a pair let $Q(r)$ be the sum of these with the corresponding off-diagonal entries of the factor Gram matrices. If $Q=\sum b_j t^j$, then the derivative in $t$ of $Q-1/r$ lies in

$$ b_1+[-R,R]+h/r^2,\qquad R=\sum_{j\ge2}j|b_j| . $$

Use this interval and the center value to bound nonedge prices by the mean value theorem. The 231 nonedge tests are independent.

For each triangle, the three chord segments can have different bisection depths. [bounds.h](bounds.h) uses the determinant $D_q$ and partial derivatives in [the transfer proof](../bulk/README.md). A centered enclosure of $D_{1/.607^2}$ with negative upper endpoint excludes the box. Otherwise require strictly positive $D_1$ throughout or subdivide. The inverse sines at the center give the angular values, then the gradient over the box encloses each angular term. For the weighted sum of angles first combine the common coefficient of $\partial_a\sum s_i$; the two remaining terms have coefficient differences. Derivatives of the positive part are enclosed in $[0,1]$ across a knot. The center plus the interval gradient on the normalized box gives an upper bound by integrating along line segments. Shared geometry cache entries use the ordered triple of dyadic indices and are used only with full identical root intervals.

The running estimate for each maximum can start at any value. A box passes only when its **upper** bound is below the current estimate plus allowance. The estimate can only increase. In a sufficiently narrow box the algorithm can raise it to include the box's whole upper bound. This may lose precision but never coverage. At the last representable depth a whole interval upper bound can be charged instead of further subdivision. Needing deeper subdivision without a valid upper bound is a failure. The parent comparison subtracts every final upper bound from the signed angular sum minus half the harmonic trace. A leaf succeeds only by an exact strict comparison with 243.8127603.

## Search and limits

[solve.cpp](solve.cpp), [polish.cpp](polish.cpp), [tree.cpp](tree.cpp) and [pack.py](pack.py) are numerical research programs. The search starts from degree-13 numerical factors from [the matrix solver](../fast/exp.cpp). Repeatedly select candidate maximizing triples and adjust the Gram factors and angular multipliers. A useful splitting heuristic is to find an edge for which the two adjacent faces have very different currently maximizing lengths. A search failure and a sampled positive margin have no role in the checker.

The [four numerical 430 probes](branches430.txt) use the proposed two splits in [the original strategy](../ROUTE.md). The columns give the imposed edge bounds in thousandths, initial and adjusted sampled margin, CPU time, and proposed next split positions. None is an exclusion. For the [nested diagnostic](path430.txt) we followed the child containing the reference in 69 successive edge splits. After the preliminary all-edge tests, columns are step, edge, endpoints, cut, reference chord, previous score, retained score and opposite score. The final sampled score stayed around $-.0173$. These numbers describe a particular relaxation and optimization effort. They do not prove a bound on the cost of a different proof. The data show why extrapolating the small successful trees to the candidate would be unjustified.

## Certified partial restrictions on 430

Run `python3 -B cells/check.py --slabs` with the same prerequisites. [slabs.cpp](slabs.cpp) applies the identical bound to the five **separate** closed subsets specified in [slabs.xz](slabs.xz). The stream starts with the number of tests. Each header gives the edge number, lower and upper endpoints in thousandths and tolerance in millionths, followed by one witness as above. In the 430 labeling the resulting **necessary** bounds on an as yet unexcluded minimizer are

$$ r_{0,1}<1.010,\qquad .610<r_{3,11}<1.150,\qquad .610<r_{0,6}<1.150. $$

The checker prints both endpoints and the exact signed lower-bound numerator on scale $2^{42}$. Both the minimum and the saddle pass these restrictions. The five successful tests exclude only the complementary slabs. They do not prove global localization.

## Implementation cross-check

The file [replay.txt](replay.txt) contains the nine checked trees, with leaf indices, lower numerators, displayed surplus, and counts of face and nonedge visits. The new comparisons are also applied to the identical oriented words in the five-connected branch of the [global accounting](../engine/account.py). The adaptive method closed 8394 with three leaves, 1577 with ten, 1040 with sixteen, and 1502 with nineteen. The numerical source files are useful for generating other witnesses. Success is decided solely by the verified stream.

## A simultaneous bound on all edges of graph 430

[aggregate.py](aggregate.py) uses the same edge ordering and the center $P$ of the local minimum in [the contraction test](../contraction/README.md). For $t_e=x_i\cdot x_j$, it verifies
$$\sum_{e=ij\in G_{430}} (t_e-P_i\cdot P_j)^2 < .518$$
on the entire labelled graph at the incumbent cutoff. The [binary-state refinement](../patterns/README.md) gives a slightly smaller bound.

Let $a_e$ be the supplied rational approximation to $P_i\cdot P_j$ on scale $10^8$. Its error is checked below $5.1\cdot10^{-9}$. Assess the modified objective $E-\beta\sum_e(t_e-a_e)^2$ at $\beta=3/10$. The identity
$$
(t-a)^2=\tfrac23P_2(t)-2aP_1(t)+(\tfrac13+a^2)
$$
means that we add the two nonconstant coefficients times $\beta$ to the corresponding edge price and subtract the constant times $\beta$ from the final lower bound. The original matrix factors and their trace terms are unchanged. Only the linear combination used to price each side changes. Each triangle receives half the side price.

[aggregate.cpp](aggregate.cpp) takes the downward-rounded lower numerator $1071617520824380$ on scale $2^{42}$ from the modified objective. At $E\le243.8127603$ the sum of squared errors with respect to the supplied $a_e$ is less than .5179. Replacing the rounded targets by the true center inner products increases the bound by less than $10^{-6}$ since all the inner products and targets lie in $[0,1]$ and $2\cdot69\cdot5.1\,10^{-9}<10^{-6}$. The cutoff here leaves considerable room for improvements. The conclusion falls short of a bound on every individual chord error of .013.
