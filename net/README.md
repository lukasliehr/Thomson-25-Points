# Eight choices and 39 actual edge lengths

**Global reduction.** Take any minimizing hull triangulation, placed in the [common labels of the 19-map theorem](../refined/FRAME.md). One of the same [eight ordered matchings](choices8.txt) works. After choosing it, a minimizing configuration is determined up to an orthogonal transformation by **39 actual triangulation-edge lengths**. These lengths belong to a tree of 19 oriented triangles on 21 retained vertices. The four omitted points are recovered from the forces at four anchors. There are only [22 such triangle constructions](triangles.txt) in total over all 19 maps and eight matching indices. No hypothesis on the symmetry or on the locations of the missing points is needed.

This is an alternative to [the direct 39-coordinate chart](../anchors/README.md). It uses a different price certificate, a slightly larger allowed score and an input domain in the same quantities used by the global graph bounds. The choice of lengths is discrete and can depend on the map and matching. Keeping all 22 domains is sufficient. There is no minimality claim about the numbers eight and 22.

## Replay

Run the [map reduction](../refined/README.md), [support bound](../globalplus/SUPPORT.md) and [four-anchor mathematics](../anchors/README.md) first. The stopping examples also use the [partial matching proof](../completion/README.md) and [local orbit classifications](../arcglobal/README.md).

~~~sh
python -B net/price.py --jobs 4
python -B net/triangles.py
python -B net/boxes.py --jobs 4
python -B net/inverse.py
~~~

## Choice of omitted labels

Each matching line has four pairs $a_i,p_i$ in template coordinates. Omit the $p_i$. Set $r_i=|a_i-p_i|$, $s_{ij}=|a_i-p_j|$ for $i\ne j$, $L=3.1$, $C=2.178$. Use the [same score](../anchors/README.md#one-small-comparison-per-graph)
$$
 \mathcal S=\sum_i(1-1/(L r_i^3))_+^2+\sum_{i\ne j}(C/(L s_{ij}^4))^2.
$$
Average over the eight matchings with each individual summand capped at one, obtaining $\bar S$. The [existing integer verifier](../anchors/price.cpp) gives, with a different positive multiplier on each map,
$$
 E-\beta\bar S+.85\beta\ge N/2^{42}.
$$
[price.py](price.py) compares $.85+(243.8127603-N/2^{42})/\beta$ strictly to **.976**. Thus a minimizing configuration has a matching of score below .976. Capping is immaterial on that matching. The [data](prices8.xz) encode the word ID, multiplier in thousandths and tolerance in millionths in each header row. The 19 integer arrays after the blank line use the spline format with signs encoded by even/odd integers and the four bytes separated into planes, least significant first. The graph permutations and endpoint types are checked.

For two such completions the [inverse estimate](../anchors/README.md#interpolating-two-endpoint-estimates) has divisor at least $3.1(1-\sqrt{.976})>.037$. In particular two anchor-balanced completions with the required score and short lengths cannot differ. When the trial and the solution have different scores, use the geometric mean of their divisors. Do not apply a .85 filter to a choice justified only by this proof.

The [solid-ball contraction](../anchors/SOLVER.md) works here as well. Using a spacing of $1/5000$ instead of $1/500$ gives $q<.988+4(5.2)/5000<.993$ for some choice of length bounds, as $\sqrt{.976}<.988$. The mesh is an existence argument. [inverse.py](inverse.py) instead uses one fixed set of trial cutoffs to propose rows from zero, followed by midpoint inverse steps. It then normalizes the proposals, uses the residual with true score limit .976 and returns enclosures of all 300 products. A successful residual check needs no assumption that the proposal cutoffs hold at the solution. A failed trial is inconclusive.

## Oriented reconstruction

[triangles.py](triangles.py) verifies the 22 rows. Each row starts with a zero-based matching index. In the following triples the letter a denotes vertex 0, b denotes vertex 1, and so on. The first two vertices of the first triple form the initial edge. For each triple $(a,b,c)$, the base $ab$ is already present and $c$ is new. Read the lengths $ac,bc$ and add these edges. There are exactly $1+2(19)=39$ distinct edges. All and only the retained labels are used, and the maximum number of attachments from the initial edge along a path is at most nine.

The checker tests each triple against the faces in the actual transported cyclic words. For all maps covered by any one row the lists of orientation signs agree up to simultaneous reversal. The code fixes the first sign positive by a possible reflection. This is valid because the origin is strictly interior and the oriented spherical triangles of the radial projection have a common orientation. Coverage is checked for **every** map and matching pair, 152 combinations. Overlaps between rows are allowed.

For the initial endpoint write $A=(1,0,0)$ and place $B=(t,\sqrt{1-t^2},0)$, with $t=1-|A-B|^2/2$. For any directed base use the orthonormal frame
$$
 (A,U,N),\qquad U=(B-tA)/\sqrt{1-t^2},\qquad N=A\times U.
$$
For the new point $Z$, let $x=A\cdot Z,\ y=B\cdot Z$ from the two input lengths and $D=1+2txy-t^2-x^2-y^2$. The azimuth of the new point satisfies
$$
 c=\frac{y-tx}{\sqrt{(1-t^2)(1-x^2)}},\qquad
 s=\frac{\epsilon\sqrt D}{\sqrt{(1-t^2)(1-x^2)}}.
$$
Here $\epsilon$ is the checked orientation sign. The frame on $AZ$ is $(A,cU+sN,cN-sU)$, giving $Z=xA+\sqrt{1-x^2}(cU+sN)$. Reverse a base by replacing its frame by $(B,\sqrt{1-t^2}A-tU,-N)$. The code forms both new edge frames and intersects the resulting intervals for the row of $Z$.

Each length is between .5838 and 1.168. Every base sine exceeds .55. For circumradius $R$, height $h$ and sides $a,b,c$ of an actual face,
$$
 \sqrt D=2h\,\mathrm{area}=\frac{habc}{2R}>\frac{.812(.5838)^2}{2}>.138 .
$$
This uses the [support and separation bounds](../globalplus/SUPPORT.md). It includes triangles on quadrilateral faces. These inequalities justify the interval clipping in the construction. When all 39 lengths are given exactly there is no further folding choice. The result on 21 rows now combines with the anchor inverse.

## Stopping boxes

[The quantitative comparison](BOXES.md) certifies a simultaneous half-width **.00065** in the 39 lengths at each of the four reference vectors in every reconstruction. The direct force-inverse test uses a smaller example width, .0000008. These comparisons address specific parts of each domain. They leave the rest open.
