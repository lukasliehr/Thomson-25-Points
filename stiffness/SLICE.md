# From 31 positive directions to a local search in 16 variables

Use the [tangent chart and rotation slice](README.md) at a center $P$. Let the closed ball in the slice have radius $h$ in the full tangent norm. If the ball contains a stationary configuration of energy at most $243.812760299$, then the center Hessian on the slice has at least $k$ eigenvalues strictly above $w$. On every subspace on which this center test holds, the Hessian is strictly above $g I$ throughout the ball under the same hypothesis.

| Directions $k$ | Remaining dimension | Radius $h$ | Threshold $w$ | Guaranteed $g$ |
|---:|---:|---:|---:|---:|
| 25 | 22 | .00450 | 2.39 | .005 |
| 26 | 21 | .00240 | 1.30 | .028 |
| 27 | 20 | .00200 | 1.08 | .02 |
| 28 | 19 | .00155 | .84 | .018 |
| 29 | 18 | .00110 | .60 | .017 |
| 30 | 17 | .00060 | .32 | .002 |
| 31 | 16 | .00005 | .028 | .0015 |

For fixed remaining coordinates the covered part of each fiber is convex. Integrating the Hessian in its positive directions gives at most one stationary tuple on that fiber. A point on the fiber with projected gradient norm $\epsilon$ has distance at most $\epsilon/g$ to any such tuple. The assumptions allow the chart center to be a trial configuration. This result is local. One may use the [four-point reduction](../anchors/README.md) as a separate test. The dimension counts on different slices do not add.

## Verification

Run the [pole comparisons](../globalplus/RADIAL.md), [weighted trace checks](../globalplus/SPREAD.md) and then [slice.py](slice.py). For 25 directions use Section 1 of [the original argument](README.md) with $V_i>19.14$, giving a threshold $\tau=4.785$ at the stationary tuple. For 26 through 31 directions use the corresponding thresholds $\tau$ from the weighted trace result.

Use Section 2 of that argument with diameter $r=.009$, $d=1.000041$, $\kappa=.978$ and the new pointwise row bounds
$$
 (s_2,s_3,s_4,s_6,s_8)=(19.59,22.969,31.113,73.773,202.121)
$$
before inflation. In particular $\sqrt{s_4^2+4s_8}<42.16$, $\sqrt{s_8}<14.22$, $\sqrt{s_3^2+s_6}<24.53$. The Lipschitz bound for the Hessian is below
$$
 6d^3(42.16+14.22)/\kappa^4+6d^4(24.53)/\kappa^3+3rd^5s_2/\kappa^2<530 .
$$
For the rotation correction in Section 3, the perturbation of the rotation matrix is below $e=.00451$ and the center minimum singular value exceeds 4 by $(4+e)^2<25-8.54$. The stationary Hessian in the center slice therefore exceeds $\tau/(1+(e/(4-e))^2)$ on a $k$-dimensional subspace. The script checks
$$
 \tau/(1+(e/(4-e))^2)-530h>w,\qquad w-530h\ge g>0.
$$
This gives both conclusions by transport to the center and then to any other point. At a stationary center itself the radii can also be doubled if one takes the positive subspace given by the threshold $\tau$ there.
