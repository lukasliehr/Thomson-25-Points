# At most three vertices have exactly three short neighbors

Use the [short-graph notation and face inequalities](README.md). Suppose four vertices of \(G\) have degree exactly three in the short graph \(H\), and select those four. Their degrees in \(G\) could differ. All four tests below are part of [verify.py](verify.py). Each uses the same scale \(10^{11}\) as the first three tests.

The extra term in each test is a price for a short incidence at a selected vertex. In the expression on the left of the face inequality, subtract that price once for each selected endpoint of each short side of the triangle. Thus a selected vertex contributes its price exactly six times on summing the inequalities, twice per short edge. At the threshold \(0.925\) the upper subinterval applies and the edge is long. Both subinterval tests use closed domains.

## Either the four vertices induce a diamond or the energy is too high

In [cluster.json](cluster.json) use two colors, 0 for an ordinary vertex and 1 for a selected vertex. Take the pair order \(00,01,11\). The field price is the common short-incidence price \(p\). This table uses a single face threshold \(T\). The array extra supplies \(a,b\) at zero-based indices 0 and 2, both nonpositive. Make three modifications to the basic face score, in addition to the short-incidence prices.

* Subtract half the nonedge price \(C\) on every side of a triangle. This allows charging \(C\) on all 300 pairs, once per pair.
* Subtract \(a/2\) per incidence of an edge joining two selected vertices.
* Increase the face threshold by \(b\) on a triangle with all three corners selected.

Let \(e\) count the edges induced in \(G\) by the selected set and \(f\) the triangular faces having all three vertices selected. The sum of the checked inequalities gives
\[
 E>21V_0+4V_1+210C_{00}+84C_{01}+6C_{11}+46T+24p+ea+fb.
\]
If \(e\le4\), then \(f\le1\) since two distinct triangles use at least five edges. Replacing \(e,f\) by \(4,1\) gives the checked lower bound \(243.81276490014\).

A four-clique is impossible. All its triangular cycles would be faces, leaving no room on the sphere for any other vertices. Thus \(e=5\). This is a diamond, the complete graph on four vertices minus one edge. Call the two vertices of the missing edge \(P_1,P_2\), the other two \(M_1,M_2\). The central edge is \(M_1M_2\) and its two incident triangles have opposite vertices \(P_1,P_2\). Call the four \(PM\) edges the rim.

## A long central edge, or a short central edge with a short rim edge

Use classes \(O,P,M\), where \(O\) denotes the 21 ordinary vertices. Let \(p,q\) be the sums of the two \(G\)-degrees in \(P,M\), respectively. Each lies between 8 and 16. The incidence prices are now a pair of numbers \(u,v\) in price, for \(P,M\) respectively. They contribute \(12(u+v)\) in total. The nonedge prices \(C\) apply only to nonedges.

The pair order is \(OO,OP,OM,PP,PM,MM\). The last two pairs are always edges. For each rim edge, one face is \(PMM\), the other \(OPM\), since the two \(P\)'s are not adjacent. Thus the cubic transfer on that edge uses the positive sign in \(PMM\) and the negative sign in \(OPM\), with the same coefficient convention as in [the star proof](README.md#ruling-out-short-degree-two).

| Type order | Counts in order |
|---|---|
| Nonedges \(OO,OP,OM,PP\) | \(136+p+q,\ 46-p,\ 48-q,\ 1\) |
| Faces \(OOO,OOP,OOM,OPM,PMM\) | \(54-p-q,\ p-6,\ q-8,\ 4,\ 2\) |

Indeed the \(P\)'s are incident to four internal edges in total, the \(M\)'s to six, with both ends of the central edge counted. This gives \(p-4\) and \(q-6\) edges to the ordinary vertices. The two central and four exterior rim triangles use six incidences at \(P\), eight at \(M\). All remaining incidences at \(P,M\) are in faces with two ordinary corners. Subtraction gives the table.

For a \(PMM\) face let \(j\) count its long rim sides and increase its threshold by \(2jx+[j=2]y\), with \(x,y\) from extra. If \(r\) is the number of long rim edges, the total increase is \(2rx+ky\) with
\[
 \max(0,r-2)\le k\le\lfloor r/2\rfloor.
\]
This follows by distributing \(r\) among the two faces, each containing two rim edges. The verifier takes \(0\le r\le4\) in [long.json](long.json), enforcing the central chord at least \(0.925\). For [short.json](short.json) it takes \(0\le r\le3\), enforcing the central chord at most \(0.925\). It suffices to check corners in \(p,q\) since the count bound is affine in these two variables. Both tests give a contradiction.

## A short central edge surrounded by four long edges

It remains to treat the case in [outer.json](outer.json). Here all four selected vertices have \(G\)-degree at least five because each has two long edges and three short ones. For each rim edge, mark the opposite vertex on its exterior triangle. These vertices form class \(C\). The remaining ordinary vertices form class \(O\).

**The four exterior vertices are distinct, and each touches just the two selected vertices of its rim edge.** No exterior vertex can touch both \(M\)'s, since they already have their two common neighbors \(P_1,P_2\) and every triangle is facial. If the exterior vertex at \(P_1M_i\) also touched \(P_2\), the link of \(M_i\) would contain a four-cycle through that exterior vertex, \(P_1\), the other \(M\), and \(P_2\). A link is a simple cycle, so \(M_i\) would have degree four, impossible. These facts also rule out any collision of two exterior vertices.

For two exterior vertices on rim edges with a common endpoint, adjacency between them would force the corresponding triangle to be facial. If the common endpoint is a \(P\), adjacency would complete its link in four vertices and is impossible. If it is an \(M\), adjacency is equivalent to that vertex having degree five. Indeed its link already contains, in sequence, an exterior vertex, a \(P\), the other \(M\), the other \(P\), and the other exterior vertex.

The exterior vertices of two opposite rim edges cannot be adjacent. Their connecting edge, together with the two edges to the corresponding \(M\)'s and the central edge, would make a chordless four-cycle. A chordless four-cycle in a sphere triangulation separates vertices on both sides, since an empty side would require a diagonal. By the [four-cycle theorem](../separators/README.md), one side contains just one vertex. This vertex touches all four corners, in particular both \(M\)'s, hence is a \(P\). But neither \(P\) touches both exterior vertices of opposite edges.

Put \(s=\#\{i:\deg_G M_i=5\}\). There are exactly \(s\) edges of class \(CC\), each with faces \(MCC\) and \(OCC\). Indeed the possible \(CC\) edges are disjoint, and the two \(C\)'s at an \(M\) have no other common selected neighbor. Let \(r\) denote the sum of degrees of the four \(C\)'s. Then
\[
 10\le p\le16,\qquad 16\le r\le32,\qquad
 12-s\le q\le 16-3s,\qquad 0\le s\le2 .
\]

Use class order \(O,C,P,M\). The pair order is \(OO,OC,OP,OM,CC,PP,CP,CM,PM,MM\), of which the first eight may be nonedges. There are four edges of each of the types \(CP,CM,PM\), one central edge and \(s\) of type \(CC\). Hence the \(OC,OP,OM\) edge counts are \(r-8-2s,p-8,q-10\), respectively. The remaining \(82+s-p-q-r\) edges have type \(OO\).

| Type order | Counts in order |
|---|---|
| Nonedges \(OO,OC,OP,OM,CC,PP,CP,CM\) | \(54-s+p+q+r,\ 76-r+2s,\ 42-p,\ 44-q,\ 6-s,\ 1,\ 4,\ 4\) |
| Faces \(OOO,OOC,OOP,OOM\) | \(66+s-p-q-r,\ r-12-2s,\ p-10,\ q-12+s\) |
| Faces \(OCC,OCP,OCM,CCM,CPM,PMM\) | \(s,\ 4,\ 4-2s,\ s,\ 4,\ 2\) |

The last line follows by inspecting the second face at each \(CP,CM,CC\) edge. These faces account for all triangles with at least two vertices outside \(O\). Subtracting their corner incidences from \(r,p,q\) and their face counts from 46 gives the preceding line. The price field again contributes \(12(u+v)\). For fixed \(s\) the bound is affine in the three degree sums, and ring_bound checks their box corners.

The transfer array is indexed by \(CC,PP,CP,CM,PM\), omitting the first four pair types and the central edge. There is no \(PP\) edge. The transfer signs on the other four types are

| Edge | Positive face | Negative face |
|---|---|---|
| \(CC\) | \(CCM\) | \(OCC\) |
| \(CP\) | \(CPM\) | \(OCP\) |
| \(CM\) | \(CPM\) | \(OCM\) or \(CCM\) |
| \(PM\) | \(PMM\) | \(CPM\) |

Thus every transfer cancels. The verified lower bound \(243.81997973803\) excludes this last case. No choice of four vertices of short degree three is possible.
