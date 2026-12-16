# Enforcing consistent edge decisions by variable elimination

[The short graph theorem](../link/README.md) is useful even with a fixed triangulation. We can bound an energy over an entire union of edge-length boxes without entering each one. The example here gives a necessary bound on graph 430 for the **sum** of the 69 squared errors in the edge inner products. Let $P$ denote the rational center in the [430 labeling](../contraction/README.md). Then
$$
\sum_{ij\in E(G_{430})}(x_i\cdot x_j-P_i\cdot P_j)^2 < 0.514316.
$$
This is still far from the local stopping criterion. The separate [whole-domain proof](../cells/README.md) gives .518. The calculation here also uses smaller arithmetic tolerances.

Run the following from the project directory after the structural checks and the graph accounting.

```bash
python -B patterns/layout.py
python -B patterns/conditional.py
```

## Decomposition cost

The variable $b_e$ of an edge is zero for $r_e<.925$ and one otherwise. Give each triangular face a table indexed by its three bits. Each entry is an upper bound on the face price on the corresponding closed side intervals $[.58,.925]$ and $[.925,1.175]$. Overlap at the endpoints causes no loss of coverage.

Choose an elimination order by minimum fill. Join the tables containing the next edge, maximize over its bit, and replace the joined tables by this new one. The order needs no optimality certificate. The [layout program](layout.py) computes every intermediate set of variables by actual unions. Its [log](../run/layout.log) covers all 1,038 words at that checkpoint.

| Largest number of bits in a join, including the eliminated bit | Number of graphs |
|---:|---:|
| 11 | 87 |
| 12 | 446 |
| 13 | 329 |
| 14 | 174 |
| 15 | 2 |

The sum of $2^{|B|}$ over the 69 joins of every graph is 41,207,972. The largest such sum on one graph is 110,622. On 430 the largest join uses 14 bits and the sum is 71,518. These are counts of binary assignments to the joined variables, **before** charging optional integer counters, maximization of the continuous functions or any search for improved coefficients.

## Carrying two counts

For $m=\sum b_e$ and $j=\sum_f\binom{\sum_{e\in f}b_e}2$ we proved $j\le4$, $m+j\le13$. Include $j$ locally in each initial face table. Charge $m$ only when forgetting a bit. The intermediate table for each pair of counts records the largest possible sum of the prices of its original faces with the remaining bits fixed. A missing value represents impossibility.

To verify this invariant, note that the supports in **original faces** of tables that are joined are disjoint, and the already eliminated variables in one table never occur in another. Given compatible remaining bits, the assignments attaining any finite entries on the separate tables can be combined. Add prices and counters and maximize over all ways of obtaining the desired new counts. When eliminating an edge, simultaneously add its bit to the first count. Both counts are nonnegative and only increase, so discard sums beyond either budget. Induction gives an upper bound for every allowed assignment from the final table on the empty set.

[conditional.py](conditional.py) checks that the face orders agree with the input word. Finite entries are signed integers in units $2^{-42}$. Each initial absolute numerator is below $2^{51}$, so 46 such terms are strictly below $2^{57}$. The missing-entry sentinel is $-2^{58}$. Adding any two operands and then resetting missing entries fits in signed 64 bits. All comparisons with the energy cutoff use Python integers.

## The continuous part on graph 430

[prices.cpp](prices.cpp) uses the [same modified objective and factors](../cells/README.md#a-simultaneous-bound-on-all-edges-of-graph-430) as the aggregate calculation. It bounds all 368 face entries by directed intervals, with the three intervals selected according to the low three bits of each mask in side order. Nonedge bounds and trace terms are shared between the cases. Only the tolerance changes, from 22 to 10 millionths for a face. Each conditional upper sum is subtracted from the common lower term, leaving a lower bound for $E-0.3\sum(t_e-a_e)^2$.

The [replay](../run/conditional.log) has one line per feasible pair of counters. The columns give $m,j$, lower numerator, and the upward-rounded bound for the sum of squared dot errors in millionths. The last column includes one extra unit for rounding the target inner products. The largest value is 514315 at $(10,3)$. The value at $(1,0)$ is 513206. The counters and this relaxation do not force a unique short graph.

The same elimination algorithm accepts any eight prices per face. For a stronger trial one can optimize the dual against the maximizing assignments, with different witnesses on different groups of counters. A new success would require fresh rigorous prices and an exact elimination on every group.

## Audit

`python -B patterns/audit.py` canonicalizes all 1,038 residual words by trying all directed roots of degree five and both senses. Every graph has a five by the degree formulas. Every unoriented isomorphism maps this set of roots bijectively to the other set. The minimum codes are pairwise distinct. An additional [test](../run/audit.log) forces all but ten variables on 430 to zero by a penalty exceeding the range of all other scores and compares the dynamic program with explicit enumeration of 1,024 assignments. The two methods agree on all 24 attained counter pairs.
