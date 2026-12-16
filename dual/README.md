# Coupling the faces around one vertex

**Verified result.** On map 430, high ID 60, keeping the six faces around vertex 2 together improves the bound from one fixed labelled witness by at least
$$
35879394522 / 2^{42} > 0.008158
$$
relative to using six independent face maxima with those same coefficients. This compares two lower-bound calculations. It does not exclude the map or improve the published global bracket.

Run `python -B dual/check.py` from the project directory on a little-endian host with GCC, C++20 and Python's standard library. The checker uses [price.bin](price.bin) and reuses the [continuous angular price checker](../consistency/proof.h). The reference [transcript](check.log) records 869,016 triangle-box visits.

## Why the comparison is rigorous

Let $F_i$ be the face price to be **subtracted** in the [labelled matrix bound](../consistency/README.md). Around vertex 2 the neighbors in oriented order are $0,1,8,9,10,3$. Write $a_i$ for the spoke joining vertex 2 to neighbor $i$ in this cyclic sequence, $b_i$ for the rim side between consecutive neighbors, and $A_i$ for the spherical angle at vertex 2 in that face. Each $F_i$ depends just on $a_i,a_{i+1},b_i$. We have $\sum A_i=2\pi$.

Partition the spokes at .755, .850 and .955 into four closed intervals $I_0,\ldots,I_3$ spanning $[.580,1.175]$. For $s$ in $\{-.006,-.002,0,.002,.006\}$, let $K_{i,s}(p,q)$ upper-bound $F_i+sA_i$ for $a_i\in I_p,a_{i+1}\in I_q$ and unrestricted rim. The circumradius bound .607 is retained. The [C++ checker](price.cpp) computes these bounds with the old interval routine and a face tolerance of 160 millionths rounded down to the arithmetic grid. Adding $s$ to the two incident signed-angle coefficients adds exactly $s A_i$. A valid upper bound on the six prices together is
$$
B=\max_{p_0,\ldots,p_5}\min_s
  \left[\sum_{i=0}^5 K_{i,s}(p_i,p_{i+1})-2\pi s\right],
\qquad p_6=p_0.
$$
This takes 480 three-variable tests and 4,096 discrete assignments. Every admissible fan has a single consistent choice of indices, and the bound holds for every slope on that choice.

The data begin with a standard 7,226-integer witness on scale $2^{26}$. The final 18 signed 32-bit integers give one triangle per face in ten-thousandths, ordered as rim, next spoke, current spoke. Each sample separately satisfies the separation, upper chord and circumradius conditions, checked by intervals. Its price is a lower bound for that face's independent maximum. The two opposite comparisons give
$$
\sum_i\max F_i\ge -86337437543868 /2^{42},
\qquad
B\le -86373316938390 /2^{42}.
$$
The rest of the original energy bound is unchanged. The six samples need not agree on the spoke lengths. The conclusion compares a **single** fan with the original six prices. For simultaneous use at every vertex, allocating a third of each face price to each corner avoids double counting.

## Diagnostic on the 218 lower-bound leaves

The [scan on a .010 grid](leaves10.csv) uses the witnesses in [difficult.xz](../enclosure/difficult.xz), unchanged. Every measured score improved. The minimum, median and maximum sampled gains were .00179129, .00277122 and .00630823. The lowest sampled margin moved from −.03029576 to −.02801768. Five [.005 checks](leaves5.csv), including the smallest-gain leaf, gave gains of .002108–.002560. These figures are on discrete grids. They do **not** certify a uniform gain on the continuous leaves.

```sh
python -B dual/scan.py --index 60 --start 29 --stop 30 --step 5
python -B dual/scan.py --index 60 --step 10
```

Indices are zero-based in the lower-bound tree's preorder and stop is exclusive. The columns give leaf index, depth, independent margin, gain from cyclic spoke matching, gain with a single common angle multiplier per fan, gain with a multiplier allowed to depend on the whole spoke tuple, resulting margin, search visits, completion flag and CPU seconds. Ignore rows without a completion flag of 1. The scan uses NumPy and C++ and is outside the proof. It considers 15 slopes and uses maximum-sum dynamic programming around the cycle. Suffix scores at each fixed slope upper-bound every partially assigned spoke tuple. Taking the smallest such suffix bound allows early pruning.

## Joint numerical fitting

`python -B dual/optimize.py --index 60` runs the exploratory active-set fit, starting from the two fixed arrays in [seeds.xz](seeds.xz) for IDs 59 and 60. Omit the index to run both. This uses GCC on x86. Individual fits may vary with floating-point libraries.

For a fixed spoke tuple, [role.cpp](role.cpp) maximizes over each rim length with the same scalar multiplier on the angle error. The minimum of the sum of these piecewise linear convex functions is represented by mixing two active assignments with opposite angle-sum errors. The search alternates retaining such active rows and fitting the Gram factors and prices. Additional functions of a side and its signed angle are counted with coefficients $2,-1,-1$ in the three copies of a face, so they cancel in the total. [active2.cpp](active2.cpp) also allocates a graph-distance-two pair price equally to all its common-neighbor fans. With the two adjacent chords fixed at $a,b$, the nonedge cannot exceed $a\sqrt{1-b^2/4}+b\sqrt{1-a^2/4}$. It therefore uses a prefix maximum for the conditional pair price. Training can truncate the search, and the final scan is also a sampled calculation.

| High ID | Original independent | Fitted stars | With distance-two pressure |
|---|---:|---:|---:|
| 59 | −.05306134 | −.04490614 | −.04425588 |
| 60 | −.05404050 | −.04540099 | −.04483633 |

The output of each optimization stage includes the starting score **under that stage's relaxation**, the ending score and elapsed CPU seconds. The table compares sampled final scores. The strict one-fan example above uses a different fit without the side-role transfers.
