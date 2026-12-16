# What the combinatorial reductions buy

This directory records the original pilot. See [the full enumeration](../engine/README.md) for the later calculation. Only the two stored graph exclusions in this folder are used as individual energy certificates. There is no claim of an exhaustive graph cover.

## Two rings about a vertex

Let $G$ be any allowed triangulation, $d=d(v)$ and $q$ the number of vertices at graph distance two from $v$. The [short-cycle results](../separators/README.md) give an unusually useful constraint on the degrees visible as soon as the neighbours of $v$ have been processed.

$$
q=\sum_{u\sim v}(d(u)-4),\qquad 6\le q\le23-d.
\tag{1}
$$

To see the equality, the link of $v$ is an induced $d$-cycle since all triangles are facial. Each neighbour has $d(u)-3$ edges to level two. For a level-two vertex $z$, its neighbours on the link form a nonempty proper interval in cyclic order. Indeed if it touches two nonconsecutive link vertices $u,w$, then $v,u,z,w$ is a chordless four-cycle. Its isolated vertex lies on the link between $u,w$, is adjacent to both and to $z$, and has degree four. Thus the intersection is connected. If $z$ touched the entire link, all triangles of the two cones would be facial, exhausting the sphere in $d+2\le10$ vertices. This proves properness. The overcount of $z$ by the spoke sum equals the number of link edges between consecutive neighbours of $z$. Each of the $d$ link edges has precisely one opposite vertex outside the initial star. This proves the formula.

The outer lists at successive neighbours concatenate, with their common endpoints identified, to the level-two cycle. More explicitly, at each $u$ take the part of its link running outside the initial star. Each consecutive pair there is joined by an edge. Occurrences of a given level-two vertex coalesce consecutively, by the interval property and faciality of triangles. A list of length one at a degree-four neighbour simply identifies the two endpoints. The union of the incident stars has this cycle as its boundary. If $q<4$, deleting level two separates $v$ from vertices further out, contradicting four-connectivity. If $q=4$ or $5$, the cycle contains $d+1\ge5$ vertices on the inside and at least $25-9-5=11$ outside. This contradicts the separator bounds, also when the five-cycle has a diagonal.

For example, the four neighbours of any degree-four vertex have degree sum at least 22. They include no degree-four vertex. Words $5555$ and $5556$ are therefore excluded before trying any extensions.

## Every vertex has a vertex at graph distance at least three

This proves the upper inequality in (1). Use the [edge count at 1.15](../marked/DENSITY.md), the [upper chord bound](../marked/EDGE_BOUND.md) and the [support bound](../fan/README.md). Write $A=2\arcsin(1.175/2)$ and $B=2\arcsin(1.15/2)$. At most two edges have angular length at least $B$.

Suppose all vertices are within two steps of $x$ and put $p=-x$. Choose a vertex $z$ maximizing $p\cdot z$. Then
$$.795<p\cdot z\le-\cos(2A)<.809.$$
Since $-\cos(A+B)<.795$, the path $x,y,z$ uses both long edges. A second vertex $w$ with $p\cdot w>.771$ must also use a long edge, as $-\cos(2B)<.771$. It must use $xy$ first. Otherwise the only way to use the second edge $yz$ in a two-step path ending at another vertex would require the edge $xz$, which is too long.

Write $y=-c p+\sqrt{1-c^2}e$, $e\perp p$ a unit vector, $c=x\cdot y>.3096$. For $a=z,w$,
$$e\cdot a\ge\frac{.3096(1+p\cdot a)}{\sqrt{1-.3096^2}}.$$
Consequently $e\cdot z>.584$ and $e\cdot w>.576$, and the absolute third components in this frame are less than $.166$ and $.273$. Thus
$z\cdot w>.795\cdot.771+.584\cdot.576-.166\cdot.273>.83$, contradicting separation $>.5838$. Hence all vertices except $z$ have $p$-product at most $.771$.

Finally take $p'=\sqrt{1-.03^2}\,p-.03u$, where $u$ is the unit direction of $z$ projected on $p^\perp$. Its product with $z$ is at most $.809-.03\sqrt{1-.809^2}<.795$. For every other vertex the product is at most $.771+.03\sqrt{1-.771^2}<.795$, by maximizing over the cap $p\cdot w\le.771$. This violates the support bound. These decimal estimates follow by the cosine rule and squaring.

## The pilot census

The published [plantri guide](https://users.cecs.anu.edu.au/~bdm/plantri/plantri-guide.txt) counts 142,205,424,580 unlabelled four-connected sphere triangulations with 25 vertices, up to reflection. The plug-in `cuts.c` processes the final graphs of a specified part of the [plantri 5.8](https://users.cecs.anu.edu.au/~bdm/plantri/) search. It is an experiment. A compact final checker should instead impose the conditions as soon as the relevant cycles are formed.

| Successive conditions | Count in four shards |
|---|---:|
| Four-connected | 61,251,524 |
| Maximum degree at most eight | 7,065,294 |
| No adjacent vertices of degree four | 483,034 |
| No induced quadrilateral without a common degree-four centre | 338,811 |
| No induced pentagon cutting off five or more vertices on both sides | 128,605 |
| At most seven degree-four vertices | 124,326 |

For the quadrilateral test, take a nonedge $ij$ and two nonadjacent common neighbours $k,l$. The resulting four-cycle must have a common degree-four neighbour. The pentagon test enumerates chordless cycles, then removes the cycle from the graph and counts one component. The vertices in each nonempty side are connected, since faces of that disk are connected across interior edges and each interior edge has at least one interior endpoint. The last row is obtained by summing the bins of the [recorded histograms](shards.txt).

The four shards are residues 731, 6037, 3843 and 9215 modulo 10,000. They are **not independent uniform samples of triangulations**. Surviving fractions differ by shard. In particular these shards happen to have no minimum-degree-five survivors. The separate [degree-5/6 census](../graphs/README.md) matters. The raw fraction of 0.203% suggests an order of magnitude of hundreds of millions if used without further pruning. This is a sizing warning, not a population estimate with a confidence interval.

### Reproduce the sample

Set `root` to the project directory, and use a scratch directory for the external generator. The tar digest and download instructions are [here](../graphs/README.md#census-and-optional-numerical-experiments). After unpacking, with the Python environment active, run

```sh
gcc -DMAXN=32 -O3 -march=native -DPLUGIN=cuts.c -I"$root/census" -o cuts plantri58/plantri.c
for r in 731 6037 3843 9215
do
    ./cuts -c4u 25 "$r/10000"
done
./cuts -c4a 25 731/10000 sh731.txt
python "$root/census/bands.py" sh731.txt
python "$root/census/benchmark.py" sh731.txt 48 0 1
```

The first ASCII line in this filtered run has index zero. There are 30,934 outputs and 29,466 satisfy the last count bound. In this shard the extra two-ring and three wheel checks in `bands.py` do not remove any more. The [48 rows](sample.csv) were drawn without replacement with NumPy seed 202625 **from these 29,466**. Their columns give index, counts of vertices of degrees four through eight, and the sampled lower bound minus 243.8127603 on the training and validation grids. The validation range is $[.26544043,.64301222]$, median $.46350558$. Positive grid scores are not exclusions.

Run `python census/verify.py` to check the two extreme examples, which include all the needed adjacency data. They give strict interval lower bounds 243.89564 (2275) and 244.00264 (3861) with the same argument as [the six degree-5/6 examples](../graphs/README.md). These graph indices are local to the stated shard.
