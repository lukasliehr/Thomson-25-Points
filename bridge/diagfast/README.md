# Opposite diagonals in the AVX-512 search

[diag.h](diag.h) supplies the eight nonnegative terms of [the opposite chord comparison](../geometry/README.md). [The common adapter](../angfast/adapt.py) inserts them and optionally [the angular identities](../stress/README.md) into [the fast search](../../closing/search/fine.h). This code proposes witnesses. Only directed verification establishes an inequality.

## Price directions

After an ordinary fit, use the smoothed face maximizers as samples. For each of the two faces on an edge, regress the far corner vector on the shared length $a$ with ridge .001. The origin of the regression is the average $a_0$ of the two means. Write the two fitted vectors as $y_+(a),y_-(a)$. Take
$$
 R=\tfrac12(y_++y_-),\qquad w=C\cdot R,\qquad
 c_0 C=y_+(a_0)-y_-(a_0),\quad |C|=1.
$$
Only the multipliers are needed in subsequent optimizer steps. Every face sample stores its own eight coefficients per side. The opposite nonedge supplies the other part of the price on its grid and both sampling windows. During the search the linear terms are centered at $c_0/2$ on the faces and $c_0$ on the nonedge. The two opposite shifts in the lower linear term sum to zero. This reorganization preserves the price exactly before rounding.

Call `q.diagInit(8)` on an optimizer with nonempty face sample sets. The joint optimizer fits angular directions first. [Branch continuation](../angfast/SEARCH.md#carrying-a-fit-through-a-cut) can blend inherited shapes with newly fitted directions. The certificate format uses fixed offsets $0,.09,-.09$. The numerical option `DIAG_DYN=1` varies the regression intercepts, one slope, the axis and the shifts jointly with the weights. The code normalizes the axis on every call. This extra fitting time had little benefit on the tested branches.

For a separate diagnostic, `bench.py` compares the original and extended prices from identical stored samples. Count 16 also tests reverse one-sided inequalities, two positive parts and two squared-distance bounds. These additional terms are not supported by the certificate format.

~~~sh
python -B bridge/diagfast/bench.py WORK 60 59 1911 1320 --build --counts 0 8
~~~

On the four full domains the scores relative to $U$ improved as follows with 28 rounds of 170 steps after the initial fit. The restrictions on edges of 59 and 60 from [the angular closure test](../stress/README.md) were applied before fitting. The four larger local cutoffs are used.

| Word | Ordinary fit | Opposite diagonals |
|---|---:|---:|
| 60 | −.05481 | −.05292 |
| 59 | −.05402 | −.05197 |
| 1911 | −.04990 | −.04730 |
| 1320 | −.04112 | −.03972 |

All eight entries are numerical estimates. The full-domain values alone do not predict tree sizes.
