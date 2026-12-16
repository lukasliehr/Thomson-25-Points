# Three-connectivity of the short-edge graph

Let \(G\) be any triangulation of the facets of a putative global minimizer for 25 points. Let \(H\) consist of all chords **strictly shorter than \(0.925\)**. By [exposure](../marked/README.md) these are edges of \(G\).

**Theorem.** Every vertex of \(H\) has degree at least three. At most three vertices have degree three in \(H\). The graph \(H\) stays connected upon deletion of any two vertices, so its embedding is polyhedral. These conclusions hold before the large graph enumeration.

Run this from the project directory with Python and python-flint.

    python -B short/verify.py

The proof uses the [pair](../marked/README.md), [cofacial](../marked/EDGE_BOUND.md) and [support and upper degree](../fan/README.md) bounds, [four-connectivity](../valence/README.md), the [separator bounds](../separators/README.md) and [the initial short-graph proof](../link/README.md). In particular all degrees of \(G\) lie between four and eight. There are 69 edges and 46 faces. All edges have chord in \([0.5838,1.175]\) and the chord circumradius in each triangle is at most \(0.607\). Each triangle of the graph is a face. The short graph is two-connected with minimum degree at least two. For any subset of long edges, at most four triangles can contain two or more of that subset.

| Contrary hypothesis | Table | Exact lower bound for \(E\) |
|---|---|---:|
| A vertex has two short neighbors | [star](star.json) | 243.81916471093 |
| A two-vertex cut with smaller group of size 2 through 5 | [small](small.json) | 243.83252887439 |
| A two-vertex cut with smaller group of size 6 through 11 | [large](large.json) | 243.81705914195 |
| Four short-degree-three vertices with at most four induced edges of \(G\) | [cluster](cluster.json) | 243.81276490014 |
| They induce a diamond with long central edge | [long](long.json) | 243.8134523125 |
| The central edge and at least one rim edge are short | [short](short.json) | 243.8194631494 |
| The central edge is short and all four rim edges are long | [outer](outer.json) | 243.81997973803 |

Each bound exceeds \(243.8127603\), contradicting the [feasible upper bound](../local/README.md). [The argument for the last four rows](THREES.md) uses the face inequality below with extra prices on short incidences.

## Local inequalities

Each table assigns a class to each vertex. All stored coefficients are integers in units of \(10^{-11}\). For a pair of classes \(p,q\) let
\[
 P_{pq}(r)=\sum_{l=1}^{13} h_{pq,l}P_l(1-r^2/2),
 \qquad g_{pq}(r)=\tfrac12\big(1/r-P_{pq}(r)\big),
\]
where \(P_l\) denotes the Legendre polynomial with \(P_l(1)=1\). Each matrix \(h_{\cdot,\cdot,l}\) is positive semidefinite. The [matrix addition formula argument](../stronger/README.md) gives
\[
 E\ge -\tfrac12\sum_{i,l} h_{p_i p_i,l}+\sum_{i<j} 2g_{p_i p_j}(r_{ij}).
\]
On each possible **nonedge** class pair the verifier checks \(2g_{pq}(r)>C_{pq}\) for \(0.925\le r\le2\). The constant \(C_{pq}\) is charged only on nonedges in the first three tests. Split the remaining edge terms equally between their incident faces.

For a face, denote by \(r_i\) the chord opposite its \(i\)-th corner, by \(c_i\) the cosine of the opposite Euclidean angle, and by \(\alpha_i\) the spherical angle at the corner. Write \(s_i=\arcsin(2c_i/\sqrt{4-r_i^2})\). By [the angle identities](../graphs/README.md), \(\alpha_i=s_j+s_k\) for the other two indices \(j,k\), and \(\sum\alpha_i=2\pi\) around each vertex. The two opposite cosines across any common edge have nonnegative sum, including at a flat diagonal.

For each class \(p\) there is a free angle multiplier \(\lambda_p\) in the field angles and two numbers \(a_p\ge0\ge b_p\) in mark. Put
\[
 Q_p(\alpha)=\max\{a_p(\alpha-2\pi/5),\, b_p(\alpha-2\pi/6)\}.
\]
**This extra term has nonnegative sum around every vertex.** If the degree in \(G\) is at most five, sum just the first branch to get \(a_p(2\pi-d\,2\pi/5)\ge0\). If it is at least six, sum the second. This exploits integrality of the degree even when it is unknown.

Write \(w_{pq}\) for the piecewise linear nonnegative edge multiplier, zero through \(0.73\) and interpolating the nine values in knots at \(0.78,0.83,\ldots,1.18\). On some oriented face incidences there is also a signed transfer \(\tau_i\) specified below. For every allowed face type \(t\), the checked inequality is
\[
 \sum_{i=1}^3\left[g_{p_jp_k}(r_i)-w_{p_jp_k}(r_i)c_i
   -\tau_i(r_i)-\lambda_{p_i}\alpha_i-Q_{p_i}(\alpha_i)\right]>T_t .
\]
Transfers cancel and the \(w\) and \(Q\) terms have nonnegative total when moved to the right. The checker verifies \(V_p<2\pi\lambda_p-\sum_l h_{pp,l}/2\) for the entries of vertex. Therefore
\[
 E>\sum_p V_p n_p+\sum_{pq}C_{pq} N_{pq}+\sum_t T_t F_t,
\]
where \(n,N,F\) are the vertex, nonedge and face counts. The rest of the proof supplies all necessary counts.

## Ruling out short degree two

Select a vertex \(X\) with two short neighbors \(Y\). The other \(l=d-2\) neighbors of \(X\) are class \(L\), and the \(r=24-d\) remaining vertices are class \(R\). In this paragraph \(d\) is the degree in \(G\). Use class order \(R,L,Y,X\) and pair order
\[
 RR,RL,RY,RX,LL,LY,YY,LX,YX,XX.
\]
Only the first seven can be nonedges. The tests use \(LX\ge0.925\) and \(YX\le0.925\).

The link of \(X\) is a chordless cycle, since every triangle is facial. Let \(a\in\{0,1\}\) record adjacency of the two vertices of \(Y\). Then \(d-4+a,\ 4-2a,\ a\) count the link edges of types \(LL,LY,YY\). The opposite triangle across each such edge has its third vertex in \(R\), since a cycle of length at least four has no triangle. Let \(p\) be the sum of degrees of the two \(Y\)'s and \(q\) the sum for \(L\). There are \(p-6\) edges \(RY\) and \(q-3l\) edges \(RL\), as each link vertex has one central and two rim neighbors. Thus \(69+d-p-q\) edges have type \(RR\). Subtract these and the link and spoke counts from the numbers of pairs to obtain the seven nonedge counts in degree_bound.

The face order and multiplicities are

| Types | Counts in order |
|---|---|
| \(XLL,XLY,XYY\) | \(d-4+a,\ 4-2a,\ a\) |
| \(RLL,RLY,RYY\) | \(d-4+a,\ 4-2a,\ a\) |
| \(RRR,RRL,RRY\) | \(46+2d-p-q,\ q-4l,\ p-8\) |

Indeed each link vertex occurs in four faces in the first two rows, so the remaining incidences at \(L,Y\) give the last row. For each rim type \(LL,LY,YY\) in order, the transfer field gives \(u,v,w\) for the polynomial \(z(u+z(v+zw))\) with \(z=r_i-0.75\). Use this transfer for the rim edge in the first row and its negative in the second row, zero elsewhere. For each \(d,a\) the lower bound is affine in \(p,q\), so testing the four corners of \([8,16]\times[4l,8l]\) suffices even if some corners are unattainable. This finishes the degree bound.

## Removing two vertices

Assume \(H-S\) disconnected for \(S=\{u,v\}\). Every component has size at least two by the degree bound, and has short neighbors at both \(u,v\) by two-connectivity. In the connected graph \(G-S\), contract those components and cut one edge of a spanning tree of the contracted graph. Uncontract to obtain \(A,B\), each connected in \(G\), with no short edge between them. Put \(a=|A|\le b=|B|=23-a\), so \(2\le a\le11\). Use classes \(A,B,S\) with all \(AB\) edges restricted to lengths at least \(0.925\). There are no transfers. Pair and face types are in lexicographic order, with \(SSS\) omitted.

Let \(r,s,i,j,w\) count faces \(AAB,ABB,AAS,BBS,ASS\), respectively. Let \(c\) be 1 if \(uv\) is an edge of \(G\), 0 otherwise, and let \(h=2-c\). The numbers of faces and edges are

| Type order | Counts in order |
|---|---|
| \(AAA,AAB,AAS,ABB,ABS,ASS,BBB,BBS,BSS\) | \(2(a-1)-r-i,\ r,\ i,\ s,\ 2h,\ w,\ 2(b-1)-s-j,\ j,\ 2c-w\) |
| \(AA,AB,AS,BB,BS,SS\) | \(3(a-1)-r-i,\ r+s+h,\ i+h+w,\ 3(b-1)-s-j,\ j+h+2c-w,\ c\) |

To see this, the induced graph on \(A\) is connected and its complementary vertices form a connected graph. In the plane embedding exactly one region of the induced graph contains vertices outside \(A\). Every other region is an original triangular face \(AAA\). Euler gives \(E_{AA}=a-1+F_{AAA}\), also when the induced graph is a tree. Counting edge incidences gives \(2 E_{AA}=3F_{AAA}+r+i\). This proves the \(A\) entries and the corresponding calculation works for \(B\). There are \(2c\) triangles with two vertices of \(S\). Subtracting from 46 yields \(F_{ABS}=2h\), and the other edge counts follow by incidences.

Mark precisely the \(AB\) edges. The [marked subset bound](../link/README.md) implies \(r+s\le4\). Let \(e_A,e_B\) be the numbers of distinct endpoints in the two groups. Each \(A\) vertex has an \(A\) neighbor by connectivity. Count the blocks of \(B\) neighbors in its cyclic link. The total block count over \(A\) is the number of \(AB\) edges minus the number of adjacent pairs of \(B\) neighbors, namely \((r+s+h)-s=r+h\). Thus \(e_A\le r+h\) and likewise \(e_B\le s+h\).

Deleting \(S\) together with the \(e_A\) endpoints separates the remaining \(A\) vertices from \(B\), if any remain. The same holds with the letters reversed. We use these consequences of four-connectivity and the [short separator theorem](../separators/README.md).

* A cut of size four cannot leave two groups of size at least two with one group connected and no edges between groups.
* A cut of size five cannot leave two such groups of size at least five.

For completeness, take the boundary modulo two of all faces incident to the connected group. Its boundary edges have endpoints in the cut. This even graph decomposes into edge-disjoint simple cycles. For any vertex in the other group at least one such cycle separates it from the connected group, by parity along a generic arc. Triangles cannot separate. At most one cycle of length at least four occurs. Two edge-disjoint four-cycles on at most five vertices are impossible, since they share at least three vertices and each uses at least two edges of a common triple. A four-cycle and a five-cycle would use at least seven edges on the four common vertices. Two five-cycles would require the nonplanar complete graph on five vertices. Thus a single cycle separates the full groups. The claimed consequences now follow from the separator theorem.

In particular \(e_A\ge2,\ e_B\ge3\), using \(a\ge2\) and \(b\ge12\). If \(a\ge4\), then \(e_A\ge3\). If \(a\ge8\), then \(e_A\ge4\). If \(a\ge5\), then \(e_B\ge4\). These necessary conditions hold also for their upper bounds \(r+h,s+h\).

The function cases enumerates the counts with the following additional elementary restrictions. Counts are nonnegative, the \(AA,BB\) counts are at least \(a-1,b-1\), and the planar bound \(E_{AA}\le3a-6\) applies for \(a\ge3\). Both \(E_{AS},E_{BS}\) are at least two. The total degree of each group is between four and eight times its size. This gives \(0\le i,j\le16\) from the degree sum at \(S\). Finally \(2E_{AA}+E_{AS}\ge3a\) and \(2E_{BB}+E_{BS}\ge3b\) since all \(AB\) edges are long. Subtract the edge counts from the pair counts for the nonedges. The two resulting lists have 746 and 657 tuples. The table bound contradicts \(E\le243.8127603\) for every tuple.

## Verification method

The [checker](verify.py) imports the univariate polynomial and exact positive-semidefinite tests from [the earlier table checker](../stronger/verify.py). It checks the three-variable face inequalities with 96-bit Arb arithmetic using the [centered derivative formulas](../graphs/README.md). In a fixed chord box, each spline segment is affine. Intervals split at every knot and at \(0.925\). The two affine branches of \(Q\) are evaluated at the box center, and their slope hull encloses every directional contribution along a segment. Thus the mean value estimate stays valid across their intersection. The code only orders sides that have identical roles. A box can be pruned if its Euclidean circumradius constraint fails. Each other accepted box passes a strict interval inequality, and any depth-limit failure aborts. The floating-point subdivision choice never decides acceptance. All final sums of counts times stored prices use Python integers.
