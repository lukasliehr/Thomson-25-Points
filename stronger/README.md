# Universal bounds from colored Delaunay triangles

These calculations use two reusable tables. The degree table has five colors. The second table has three colors and uses the vertices on **both** sides of each edge. Either table produces a rigorous lower bound for every allowed coloring. A search program only needs to find one coloring that excludes a given graph.

The proofs assume a sphere triangulation obtained by triangulating the facets of a putative minimum, with every support plane at height above \(0.795\), the origin inside the hull, all chords longer than \(0.5838\), all nonedges longer than \(0.925\) and each edge shorter than \(1.175\). These follow from the [cap bound](../fan/README.md), [pair bounds](../marked/README.md) and [cofacial bound](../marked/EDGE_BOUND.md). Any triangulation of a coplanar polygonal facet is allowed.

## Replay

Run from the project directory with Python and python-flint.

    python -B stronger/verify.py

This checks both tables, including all continuous inequalities. No optimizer is required. The table files consist entirely of signed integers.

| File | Colors | Circumstances | Entries for faces | Accepted triangle boxes |
|---|---:|---|---:|---:|
| [psd.json](psd.json) | 5 | Color 0 must be independent | 30 | 768,379 |
| [third.json](third.json) | 3 | Any vertex coloring | 165 | 5,126,668 |

To measure the five-color table with colors equal to degree minus four, pass one or more files of plantri ASCII rows to the optional [counting program](count.py). It assumes valid triangulations with independent degree-four vertices, skips rows with degrees outside 4 through 8 or more than seven vertices of degree four, and prints counts. This experiment on the [pilot census](../census/README.md) gave the following results. Each row describes only the specified sample.

| File | Considered | Excluded | Left |
|---|---:|---:|---:|
| sh731.txt | 29,466 | 29,075 | 391 |
| sh6037.txt | 39,785 | 38,484 | 1,301 |
| sh3843.txt | 27,621 | 26,230 | 1,391 |
| sh9215.txt | 27,454 | 27,356 | 98 |
| all5.txt | 21,092 | 4,742 | 16,350 |

Thus the degree assignment alone excludes 121,145 of the 124,326 mixed rows in the first four batches.

For the 3,008 rows of the high.out batch of the current enumeration, [high.txt](high.txt) holds 1,550 exact label witnesses. The weakest successful bound exceeds the cutoff by at least 33,543 units of the final integer scale, or 0.0000033543. The remaining 1,458 rows are in [left.out](left.out). These numbers depend on the input batch and on which valid witnesses were found. They do not predict the number of open graphs after later filters.

The [three-color filter](filter.py) can use any surviving files of rows in the format “identifier ASCII-word”, with no header. The identifier may be a row number or the number 25. Supply one or more filenames at the end of the command. The first command requires g++ and searches for colorings, then checks the results. The second command replays the witnesses with Python only. Each invocation verifies the table before applying it.

    python -B stronger/filter.py --find --starts 300 --witnesses labels.txt --remaining left.out input.out
    python -B stronger/filter.py --witnesses labels.txt --remaining replay.out input.out

To check the supplied witnesses against a regenerated high.out and compare the residue, use

    python -B stronger/filter.py --witnesses stronger/high.txt --remaining replay.out high.out
    cmp replay.out stronger/left.out

A witness row contains the exact ASCII word and a string of 25 digits in vertex order, each 0, 1 or 2. A witness applies only to identical words. The checker validates the links, recovers the oriented faces and their opposite vertices, and sums the prices using Python integers. Each original row whose word has no accepted witness is written to the remaining file, in input order. The optional [search program](seek.cpp), adapted from [the bulk label search](../bulk/labels.cpp), performs coordinate ascent with several initial colorings and perturbations. No claim is made that it finds the best coloring. The graph generator's coverage must be established separately.

## Energy and table entries

Let the color at \(x_i\) be \(p_i\). All color pairs are unordered except where explicitly ordered below. The keys for color pairs and triples are in lexicographic order, with repetition permitted. In the table data, divide h, angle, knots and transfer by \(10^{11}\) and divide C, D and T by \(10^{10}\).

For degree \(l=1,\ldots,13\), form the symmetric matrix \(M_l\) from column \(l\) of h. The verifier checks \(M_l\succeq0\) by exact rational Schur complements, requiring a zero pivot to have a zero row. With the Legendre polynomial \(P_l(1)=1\) set
\[
  H_{pq}(r)=\sum_{l=1}^{13}(M_l)_{pq}P_l(1-r^2/2).
\]
The nonedge calculation proves \(1/r-H_{pq}(r)>C_{pq}\) on \([0.925,2]\). For each color \(p\), the coefficient \(\lambda_p\) in angle satisfies
\[
 D_p < 2\pi\lambda_p-\tfrac12\sum_l (M_l)_{pp}.
\]
The nonnegative multiplier \(\mu_{pq}(r)\) is linear between the six knots \(0.78+0.08i\) for \(0\le i<6\), with values from knots. Add zero-valued endpoints at \(0.70\) and \(1.26\), and use zero beyond.

Fix a triangle at support height \(h\) and an edge of length \(r\). Let \(A\) be the Euclidean angle opposite the edge, \(p,q\) its endpoint colors, \(u\) the color at the opposite vertex in this triangle, and \(v\) the color at the opposite vertex in the other triangle. Thus
\[
 r=2\sqrt{1-h^2}\sin A,\qquad
 \phi_h(A)=\arctan\big(\cot A/h\big).
\]
The [fan geometry](../fan/README.md) shows that the spherical angle at a vertex equals the sum of the two \(\phi\)'s for the edges through that vertex. Also, the two opposite Euclidean angles across an edge sum to at most \(\pi\), so their cosines have nonnegative sum.

In the five-color table use \(\tau_{uv}(r)=0\) and assign state \(u\) to this corner. In the three-color table assign state \(3u+v\), and for the unordered pair \(\{u,v\}\) let \(a,b,c\) be its entries in transfer. Use
\[
 \tau_{uv}(r)=\operatorname{sign}(u-v)\,(r-0.75)
 \big(a+b(r-0.75)+c(r-0.75)^2\big).
\]
Write \(f\) for the sorted triple of corner states of this triangle. The five-color state list omits triples with two or more zeros. For all remaining states the verifier proves
\[
 \sum_{\text{edges in the triangle}}
 \left[
   \frac{1/r-H_{pq}(r)-C_{pq}}2
   -\mu_{pq}(r)\cos A
   -(\lambda_p+\lambda_q)\phi_h(A)
   -\tau_{uv}(r)
 \right]>T_f .
\]

By the addition formula, the full double sum of \(H_{p_i p_j}(r_{ij})\) is nonnegative, including its polynomial diagonal value at \(r_{ii}=0\). Indeed, factor each \(M_l\) as a Gram matrix and tensor its color vectors with the vectors of the Legendre addition formula. Subtract the diagonal and divide by two to bound the sum over unordered pairs. On nonedges keep \(C_{pq}\). On edges keep \(C_{pq}\) as well, then divide the remainder equally between the two incident triangles. In the sum of their inequalities the transfers cancel exactly, the \(\mu\) terms have nonnegative total after moving them to the right, and the terms in \(\lambda\) sum to \(2\pi\sum_i\lambda_{p_i}\). This proves
\[
 \boxed{
 E>\sum_{i=1}^{25} D_{p_i}
    +\sum_{i<j} C_{p_i p_j}+\sum_{\text{triangles}}T_f .
 }
\]
The middle sum uses **all 300 pairs**. A total of at least \(2438127603000\) in stored integer units excludes the graph at \(E\le243.8127603\).

## The continuous verification

[verify.py](verify.py) checks the nonedge inequalities after multiplication by the positive chord, using exact rational Taylor bounds after rescaling each subinterval to \([-1,1]\). For triangles, the chord restrictions imply that each Euclidean angle is strictly between \(28^\circ\) and \(124^\circ\). At least one angle is at most \(60^\circ\), giving \(h<0.945\). Use Arb at 96-bit precision for all triangle tests.

At resolution \(n\), height and each angle have \(n\) equal intervals in their respective ranges. If \(j,k,l\) are the three angle interval indices, the within-interval fractions \(a,b,c\in[0,1]\) satisfy
\[
 a+b+c=n-j-k-l=\delta .
\]
This follows from \(3\cdot28^\circ+96^\circ=180^\circ\). Only \(\delta=1,2\) are needed, since the isolated corner intersections at 0 and 3 are covered by adjacent closed triangles. At the next resolution the four child triangles have indices \(2j+b_1,2k+b_2,2l+b_3\) for bits with \(2\delta-b_1-b_2-b_3\) in \(\{1,2\}\). These closed children cover the parent. The height interval is bisected independently. Equal states may be ordered by angle because swapping them preserves the tested expression.

Each term of the triangle sum depends on height and **one** angle. The code caches the value at the rectangle center and interval bounds on the two partial derivatives. In particular for \(L=1-(1-h^2)\sin^2 A\),
\[
 \partial_h\phi_h(A)=-\frac{\sin A\cos A}{L},\qquad
 \partial_A\phi_h(A)=-\frac hL .
\]
For a spline crossing a knot, both limiting derivatives are enclosed. The mean-value enclosure follows by integrating along the segment from the center, with separate smooth pieces when necessary. The only floating-point selection chooses between equivalent Taylor expansions of the same polynomial.

For any admissible choices of derivatives in those intervals, the affine enclosure reaches its minimum at a height endpoint and a vertex of the angle simplex. At \(\delta=1\) the latter uses one upper angle endpoint and two lower ones. At \(\delta=2\) it uses one lower and two upper endpoints. The verifier rounds each endpoint contribution down to integer units and minimizes over these choices. It keeps a common height endpoint for all three terms. A box can pass only if this lower bound is strictly above the stored face entry, or if the chord restrictions rule it out. Any unresolved depth limit raises an error.


## How the coefficients were found

The search used a linear program with one auxiliary lower bound for each pair class and face state. Its objective was the mean certified expression on a sample of graphs with chosen colorings. A numerical optimizer started with sampled chords and triangles, added violated inequalities, and enforced positive semidefiniteness by adding the linear inequalities associated with negative eigenvectors. The ternary version used colorings suggested by the earlier transfer tables to aim at the more difficult graphs. After rounding, the verifier was used to decrease any face bounds that needed extra margin. The stored data are sufficient for independent verification. The graph samples, objective and numerical optimizer play no role in the validity of the bounds.
