# One common triangulation with a short list of diagonal choices

All triangulations in the full reduction have a common description in the labels of catalog 8400 (word 1911). There are **62 common edges**, **32 common triangular cells** and seven quadrilaterals to triangulate. At most three choices differ from the displayed template in any one triangulation. The quadrilaterals here are combinatorial unions of two triangles. Their four points need not be coplanar.

| Position | Template diagonal | Other diagonal |
|---:|---|---|
| 1 | 0–4 | 3–5 |
| 2 | 4–13 | 5–12 |
| 3 | 7–14 | 6–15 |
| 4 | 9–17 | 8–18 |
| 5 | 13–21 | 12–22 |
| 6 | 15–23 | 16–22 |
| 7 | 21–24 | 20–23 |

The four corners are different within each row. Two rows can meet, but they use disjoint pairs of triangular cells. Thus each choice can be made without altering the replacement pair at any other position. Only the bit strings verified by [frame.py](frame.py) need be searched. A 1 means use the other diagonal. Word 60 (candidate triangulation) has code 0001000 and word 59 has code 0011000.

Run the following after the full reduction.

~~~sh
python -B refined/frame.py
python -B refined/geometry.py
~~~

There is a separate **compact** version from 25 maps. Use the same two commands with the flag `--compact`. It has 61 common edges, 30 common triangles and eight diagonal choices, again at most three changed in any one word. Replace the first position of the table by 0–1 versus 2–6, and insert a position 10–11 versus 3–19 just before 13–21. This version uses [frame25.txt](frame25.txt). The full version uses the analogous file named frame.txt.

## Why this covers the realizations

The letters in a row of the permutation file give the images of labels $0,\ldots,24$ in template coordinates, with a denoting 0. For every word take the intersection of its transported edge set with the others. The verifier locates the missing edges of the template and checks that no template triangle contains two of them. It checks that all opposite pairs are distinct nonedges of the template. For each word it flips the necessary diagonals in order, verifies the resulting edge set and checks **all 25 cyclic links**, allowing one common reversal. Thus the representation includes reflected embeddings as well. Bit patterns are distinct and the verifier counts the common triangular cells independently. This is a sufficient description. No minimality of the number of choices is used.

The 224 permanent nonedges in the full version split further. Taking the minimum of the graph distance over all the listed patterns gives 116 at distance two, 94 at distance three and 14 at distance four. The [distance theorem](../joint/README.md) therefore gives respective strict lower bounds .925, 1.20 and 1.50 on their lengths, simultaneously. The common edges are all shorter than 1.168 by [support](../globalplus/SUPPORT.md). The compact version has 118, 94 and 11 permanent nonedges in these groups.

## Using closed dot-product boxes

The [geometry filter](geometry.py) takes the 300 off-diagonal entries of the Gram matrix in the designated ordering. For each possible pattern it first applies the pair bounds, then tests each distinct triangular face only once. Write $G$ for the three-by-three Gram matrix on a triangle, $x,y,z$ for the three dot products in order opposite the corners, $D=1+2xyz-x^2-y^2-z^2$ and $w=\operatorname{adj}(G)\mathbf1$. The first entry of $w$ is $(1-x)(1+x-y-z)$ and the rest are cyclic. For an outside label let $d$ contain its three products with the corners. The necessary inequalities are
$$
 D>0,\qquad D>.812^2\,\mathbf1^Tw,\qquad w^T d\le D .
$$
Indeed the normal scaled to have dot product 1 with all three corners has coefficients $w/D$ in the basis of corners, and its squared norm is $\mathbf1^Tw/D$. A face is nondegenerate with its plane at positive distance from the origin. These are precisely the support-height and supporting-plane tests in these variables. Equality in the last test is retained. The routine rejects only on an interval contradiction and returns a superset of possible IDs.

There is also a short test in this frame for the candidate triangulation. In the full version use the six pairs
$$
 (0,4),(4,13),(7,14),(8,18),(15,23),(21,24).
$$
In the compact version substitute $(10,11)$ for $(0,4)$. If each of the six products is at least $1-.925^2/2$, [exposure](../marked/README.md) makes these six pairs edges. The only possible code is that of word 60. The checker verifies this premise if each of the six products differs from the aligned reference product by at most .069 at the candidate, or .006 at the 9050 reference. The other 294 products can be unspecified. This implication selects the triangulation in the given frame. It does not show that the realization is stationary or unique.
