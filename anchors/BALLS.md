# Stopping in the 39 coordinates

Run the [four-omission test](README.md) and the [reference comparisons](../softplus/README.md), then

~~~sh
python -B anchors/box.py
python -B anchors/balls.py
~~~

A **compatible** minimizer has the indicated directed matching, short lengths at most 1.175 and score (1) at most .85. At each row, if the 21 retained points can be matched and orthogonally aligned to the corresponding rows of the reference $P$ within the indicated joint chord distance, the full configuration is the candidate up to congruence and relabelling. The labels use the order of [centers.py](../tube/centers.py).

| Reference | Four ordered pairs $(a_i,p_i)$ | Retained radius | Hessian block bound |
|---|---|---:|---:|
| Candidate | (8,9), (22,24), (6,5), (12,11) | .0078 | 16.9 |
| 9050 | (3,10), (7,8), (24,19), (14,5) | .0078 | 16.9 |
| 429 | (21,22), (6,5), (17,16), (10,3) | .0079 | 15.5 |
| 6066 | (10,2), (23,20), (13,4), (16,7) | .0078 | 17.3 |

These are sufficient tests for the specified directed choices. There is also a [separate comparison](../completion/README.md) using only a partial matching, with no hypothesis on the other points.

## General boxes

[box.py](box.py) takes the first retained label as pole $k$, and the first other retained reference label of absolute height below .615 as meridian. The latter is $tk+\sqrt{1-t^2}u$ for a fixed unit vector $u\perp k$. Put $v=k\times u$. Each of the remaining 19 rows has the form
$$
 \frac{2z_1u+2z_2v+(|z|^2-1)k}{1+|z|^2}.
$$
Given intervals for all 39 real inputs and four unit proposal points expressed in the same frame, enclose the trial score and the four tangent force sums at the anchors. Positivity of all chords and the short length guards are checked. Equation (5) with one score at most .85 bounds the joint missing displacement by $D$. A pair has distance error at most $\sqrt m D$ for $m$ missing endpoints. An unsuccessful guard gives no conclusion. The four reference boxes exercise the general code with half-width .0001 in all inputs, using the reference rows themselves as trial completions. All operations on the proposals and bounds use outward intervals.

## Larger balls

For a radius $R$ in the table construct the trial by taking the 21 actual retained rows and the four missing rows of $P$. The trial short lengths are bounded above by their reference values plus $R$, and cross lengths below by the reference values minus $R$. These give an upper bound $s$ for its score. Its anchor forces can be bounded simultaneously.

Use the [orthogonal tangent chart](../stiffness/README.md) at $P$ without the rotation condition. The trial is $X(t)$ with $\|t\|\le R$ and $t$ supported on the retained rows, since orthogonal projection decreases lengths and all rows lie on their positive branch. Its coordinate gradient on the anchor blocks bounds the intrinsic anchor forces from above, since the singular values of the row differential are at least 1. At the reference, the checker verifies gradient norm below $10^{-9}$ and the displayed operator bound $H_0$ for the eight anchor rows of the Hessian restricted to the 42 retained inputs. It uses positive definiteness of $H_0^2 I-MM^T$ for that $8\times42$ block $M$.

Bound the Hessian Lipschitz constant $h$ by the summation in [Section 2](../stiffness/README.md#2-controlling-the-third-derivatives) with chart radius .016 and $d=1.00013$. Use row sums computed directly with chord lower bounds $r_{ij}(P)-1.415d(.016)$. This requires no stationarity of the trial. Taylor's inequality and the [inverse estimate](README.md#interpolating-two-endpoint-estimates) now give
$$
 D\le\frac{10^{-9}+H_0R+hR^2/2}{L\sqrt{(1-\sqrt{.85})(1-\sqrt s)}} .
$$
The script checks $\sqrt{D^2+R^2}$ against each [aligned tuple radius](../softplus/README.md).

In particular, simultaneous half-width **.001** in the 39 coordinates suffices at all four centers. For $q=.001$ the squared displacement at the meridian row is at most $q^2/(1-(|t|+q)^2)$ by the row derivative. For a complex coordinate initially of modulus $r$ the exact chord formula bounds the squared displacement by
$$
 \frac{8q^2}{(1+r^2)(1+(r-\sqrt2 q)^2)} .
$$
The verifier checks $r>\sqrt2 q$ and sums these bounds over the 19 free rows and the meridian.
