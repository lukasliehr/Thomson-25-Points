# Joint angle and diagonal prices

**Map 60 has a larger entry test.** Let \(P\) be the candidate reference
used in the [projection theorem](../../arcglobal/ENTRY.md). Label the
triangulation by [word 60](../../refined/left.txt). If every one of its
69 edges satisfies
\[
  \big|\,|x_i-x_j|-|p_i-p_j|\,\big|\le .080 ,
\]
then a global minimizer \(X\) belongs to the candidate orbit. This uses
the [larger local neighborhoods](../cover/README.md).
The [earlier test at .050](../geometry/README.md) uses the smaller ones.
The statement here requires the given labeling. The arbitrary-label
width of .045 in the earlier result is unchanged.

**A second certificate closes an entire branch on map 60.** Use the
[short-edge result](../stress/README.md) to start with \(r_{0,1}\le .880\).
Apply the 21 additional closed inequalities in [BRANCH](check.py), where a
triple \((e,t,b)\) imposes \(r_e\le t/1000\) for \(b=0\), and
\(r_e\ge t/1000\) for \(b=1\). A global minimizer in the resulting
box belongs to the candidate orbit. The two certificates are independent.
Neither covers all of map 60.

## Check the stored results

Run from the project root on the proof machine. Both commands require
the standard Python environment and C++20 with signed 128-bit integers.
The second additionally requires the hardware in the
[directed floating-point proof](../speed/README.md).

~~~sh
python -B bridge/angfast/check.py
python -B bridge/angfast/check.py --fast
~~~

Both enclosures include the full larger projection cutoffs in the order
0, 1, 429, 6066. These are .21870, .21870, .20045 and .20104.
For the 14 specified reference assignments let \(s_j\) be the squared
projection errors, \(\tau_j\) their cutoffs and \(\beta_j\ge0\)
the stored weights. Both numerators in the following table lower-bound
\(2^{42}(E-\sum_j\beta_j(s_j-\tau_j))\) and give a strict bound above
\(U=243.8127603\) after division by \(2^{42}\).

| Domain | Integer numerator | Integer triangle boxes | Fast numerator in the pilot |
|---|---:|---:|---:|
| [Width .080](candidate80.xz) | 1072301802680226 | 1,277,448 | 1072302002706086 |
| [21-cut branch](branch60.xz) | 1072302874682261 | 3,496,576 | 1072303783474148 |

A different minimizing orbit would satisfy \(s_j>\tau_j\) for every
assignment and \(E<U\), a contradiction. [check.py](check.py) also
recomputes the interval endpoints needed in the width test using Arb.
[packet.py](packet.py) validates every permutation, every weight, and the
rounding of the affine projection comparison. The integer ledger includes
all allowances. Different directed subdivisions can give slightly different
numerators. The fast replay tests strict positivity and runs the independent
integer sample audit.

## A kink in the shared-edge transfer

The base comparison is [the spline inequality](../../consistency/README.md).
Retain its domain, circumradius constraint, signed angles \(s_j\),
corner angles \(\theta_{f,i_j}=s_{j+1}+s_{j+2}\) and cyclic signs
\(\sigma_{fe}=\operatorname{sgn}(i_{j+1}-i_{j+2})\) for \(e\) opposite
\(i_j\). Choose one knot \(k_e\) per edge. Each additional inequality
chooses a face \(h\) and real parameters \(a,b,d,c\), and uses
\[
 z_f=c_f+\sum_{i\in f} a_i\theta_{f,i}
     +\sum_{e\subset f}\sigma_{fe}\big(b_e r_e+d_e|r_e-k_e|\big),
 \qquad C=2\pi\sum_i a_i+\sum_f c_f .
\]
The two edge functions cancel identically, even when the knot is reached
and even at a flat diagonal. The vertex angle sums give
\(\sum_f z_f=C\). The [absolute-value argument](../stress/README.md)
therefore gives
\[
 |C|+\sum_{f\ne h}|z_f|-|z_h|\ge0 .
\]
In the maximized functions add the negative absolute value on \(h\)
and the positive ones elsewhere. Subtract \(|C|\) from the final
lower bound. Repeat independently for each set of parameters. The
[opposite-diagonal inequalities](../geometry/README.md#pricing-the-opposite-chord)
are also nonnegative on the same realization, so they apply in the very
same face and nonedge maxima. The resulting evidence uses both classes
simultaneously. The verifier retains all 46 three-variable checks and
231 one-variable checks.

For the integer proof, [verify.cpp](verify.cpp) uses the signed affine
upper bounds of [the original proof](../stress/README.md#directed-arithmetic).
On a side interval the slope of \(b r+d|r-k|\) is enclosed by
\(b+d\operatorname{sgn}(r-k)\), with sign interval \([-1,1]\) if the
interval contains \(k\). This bounds both the width of \(z_f\) about
its midpoint and the derivative of the affine majorant. One may apply
the mean-value estimate on each part of the continuous piecewise
differentiable function. All signed slopes are added before taking the
absolute values in the derivative estimate. The checked charge for the
sum of all \(|C|\) values is 429 and 167 units of \(2^{-42}\),
respectively. The independent [fast implementation](../speed/combined.cpp)
uses the same integer inputs.

The text input starts as in [the diagonal checker](../geometry/proof.cpp),
with the ordinary triangulation flag zero. Its suffix is a row count, 69
knots and one record per inequality. The record consists of the distinguished
face index followed by 25 vertex, 69 linear, 69 absolute-value and 46
constant coefficients. All new reals use integer scale \(2^{42}\).
The same is true of the projection weights and diagonal data. The original
9,826 spline parameters retain their scale \(2^{26}\). The compressed files
are JSON with these arrays, the label and permutation list, and the 69
closed side ranges in thousandths. No optimizer is needed for either replay.

## Reductions on fixed domains

The table shows the effects of three search strategies on the **same**
three test boxes. The ordinary solver uses the original cut heuristic with
two initial trials. The second keeps the cuts and refits the two new
families of prices at each branch. The third starts at the same warm
parameters and chooses new cuts through the largest remaining spread. Every
entry in this table was separately checked with the directed fast verifier
and integer sample audit. CPU times cover numerical search only. Search
times in the middle column assume the split positions are already available.

| Box | Original leaves / CPU s | Reusing splits / CPU s | New splits / CPU s |
|---|---:|---:|---:|
| 60, depth 21 | 7 / 1.93 | 1 / 1.21 | 1 / 1.18 |
| 1320, depth 16 | 38 / 10.83 | 3 / 3.82 | 5 / 4.07 |
| 2464, depth 8 | 80 / 25.06 | 20 / 13.26 | 33 / 25.14 |

These three boxes follow a single greedy descent per map. A different
experiment imported the entire completed source branch **56_00000**, whose
five ancestor cuts, all on the lower side, were
\((54,880),(8,870),(29,820),(24,850),(56,910)\). Grouping at 120
source leaves gave 33 jobs. The 2,741 imported leaf proposals became
**156 verified regions**. The summed job wall time was 183.12 seconds
on a single pinned processor. The separate pack replay passed with
smallest numerator 1072301112393623. The 4,156,463-byte branch archive
was retained on the verification host. The three search trees and this
branch are performance experiments. Their sizes give no guaranteed
reduction on an entire map.

[Production use](PRODUCTION.md) covers existing trees, incomplete branches,
fresh maps and replay. [Search details](SEARCH.md) describes the optimizer,
its controls and the commands for the tests above.
