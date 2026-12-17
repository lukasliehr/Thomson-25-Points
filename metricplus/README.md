# Two stationary estimates and a smaller route through 1,038 maps

For any stationary tuple of 25 distinct unit vectors with unordered Coulomb energy $E\le243.8127603$ we prove
$$
\left|\sum_i x_i\right|<.01645,\qquad
\left\|X^TX-\frac{25}3I\right\|_F<.274.
$$
The eigenvalues of the inertia error lie in $(-.1934,.202)$. The [centroid proof](CENTROID.md) and [inertia proof](INERTIA.md) use the force identities and two related tridiagonal matrix tests. Both apply before the graph enumeration.

~~~bash
python -B metricplus/centroid.py
python -B metricplus/inertia.py
~~~

Both commands together took under .2 s on Worldstream. The inertia bound is independent of the 4,090-leaf energy floor from [rigorous](../rigorous/README.md). That separate computation is needed to claim its lower bound on $E_{25}$.

## Compact graph replay

The additional graph proof starts with the 11,389 triangulations of the [three-table reduction](../SMALL.md). A single seven-color table now excludes 7,326 rows. The remaining matrix and tree proofs have been compressed and rechecked. They give exactly the same 1,038 ordered words as the previous proof. A graph restriction alone leaves the continuous problem open.

| Stage | High branch left | Mixed branch left | Exclusions |
|---|---:|---:|---:|
| Input after three tables | 1,458 | 9,931 | |
| Seven-color table | 774 | 3,289 | 7,326 |
| Wide matrices | 234 | 941 | 2,888 |
| Adaptive trees | 206 | 832 | 137 |

Run from the root of the repository on a little-endian Linux host with the project's Python environment and C++20 compiler. Use a fresh path for `dest`. The following commands include the upstream census.

~~~bash
dest=/tmp/n25-reduced
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
bash engine/first.sh "$dest" 12
python -B metricplus/check.py --jobs 4 --residual "$dest/residual" --output "$dest/filtered"
python -B metricplus/finish.py "$dest/filtered" --jobs 4
~~~

After the 11,389-row theorem has been verified, the last two commands can instead start from the saved census. Set `out` to a new directory name. Omitting `--residual` reconstructs the list from the stored census, labels and checksums, assuming the earlier table proofs and generation. This does not regenerate the census.

~~~bash
out=/tmp/n25-verified-filter
python -B metricplus/check.py --jobs 4 --output "$out"
python -B metricplus/finish.py "$out" --jobs 4
~~~

The seven-color computation can run alone without `--output`. On the shared Worldstream server the stored-input commands took 178.112 s and 199.190 s elapsed with four workers, about 15 CPU minutes in total. The first stage uses about 220 MiB of geometric cache per worker. The second stage regenerates the wide interval table. All numerical comparisons use the existing integer and interval verifiers. No fit program or optimization package is needed.

| New file | Bytes | Contents |
|---|---:|---|
| [table.xz](table.xz) | 79,340 | One price table and 7,326 successful colorings |
| [matrices.xz](matrices.xz) | 5,222,300 | 2,888 wide-grid matrices |
| [trees.xz](trees.xz) | 937,280 | 137 adaptive trees, 186 leaves |
| Total | 6,238,920 | Previously 43,893,304 bytes in 27 files |

This replaces 85.8% of the previous witness bytes for the part between 11,389 and 1,038 graphs. The comparison excludes all source files and the common earlier census and later reductions. Specifically, the new replay does not read the following old bundles.

~~~text
fast/fullerenes.xz
fast/medium.xz
cells/trees.xz
run/exceptional.xz
run/high_extra.xz
run/high_refined.xz
run/high_wide.xz
run/mixed{000,128,256,384}.{extra,medium,more,polish,wide}.xz
~~~

Keep the earlier `run/mixed*.colors.xz` and both `run/*_left.txt`. The shared code required by the new graph route includes [consistency/proof.h](../consistency/proof.h), `cells/{bounds.h,enclose.h,graph.h,replay.cpp,partition.py,check.py}`, `fast/{records.py,verify.py,tables.py,graph.h,verify.h,check.cpp}` and the [oriented link parser](../stronger/filter.py) with its imports. It also uses the mathematical prerequisites of the original [matrix](../fast/README.md) and [adaptive](../cells/README.md) proofs.

## One price table on the remaining graphs

Use the [labelled harmonic and angular inequality](../consistency/README.md). Any assignment of colors $c_i\in\{0,\dots,6\}$ is valid. For degree $\ell=1,\ldots,13$ take a rank-one factor whose entry at $i$ is $y_{c_i,\ell}$. On an unordered pair of colors $u,v$ let
$$
g_{uv}(r)=\sum_{\ell=1}^{13}y_{u,\ell}y_{v,\ell}P_\ell(1-r^2/2)-1/r,\qquad
D_u=2\pi\lambda_u-\tfrac12\sum_\ell y_{u,\ell}^2.
$$
The rank-one restriction means the discarded harmonic term is
$\tfrac12\sum_\ell\|\sum_i y_{c_i,\ell}\Phi_\ell(x_i)\|^2\ge0$.

For a face and the edge opposite one of its corners, write $a$ for that corner's color, $b$ for the color of the other vertex across the edge, and $u,v$ for the colors of the endpoints. Write $r$ for the edge length and $s$ for the [signed angle](../graphs/README.md#turning-angular-identities-into-a-lower-bound) at the corner. Use the contribution
$$
\tfrac12 g_{uv}(r)+(\lambda_u+\lambda_v+V_{uv}(r))s
+\operatorname{sgn}(a-b) W_{uv,ab}(r).
$$
Here $V\ge0$ and $W$ have the [same linear splines and polynomial terms](../consistency/README.md#the-new-variables) as the general comparison. The color pairs in $W$ are unordered separately. The sign of the transfer reverses on crossing the edge, so the two terms cancel exactly. The $V$ terms sum to a nonnegative amount by the opposite-angle sign. This works even on a flat diagonal. The incident angle sums give the $2\pi$ terms in $D$.

The sorted triple of codes $7a+b$ determines the entire local comparison, including the endpoint pairs read from the other two codes. Sorting preserves the sum because every permutation acts by the corresponding permutation of the three side variables. Use $T$ for the negative of a verified upper bound on this sum over a triangle with sides in $[.580,1.175]$ and circumradius at most .607. For nonedges use $N$ equal to the negative of an upper bound on $g_{uv}$ over an interval ending at 2. At graph distances two, three, at least four, the starting points are .925, 1.20, 1.50 respectively by the [distance theorem](../joint/README.md). Consequently
$$
E\ge\sum_i D_{c_i}+\sum_{\text{nonedges}} N+\sum_{\text{faces}} T.
$$
The [driver](check.py) checks the source digest, reconstructs the faces, opposite corners and distance classes and passes every distinct required comparison to [prices.cpp](prices.cpp). It checks 17,321 face types in 247,387,859 triangle boxes and 84 nonedge prices in 71,846 intervals. The tolerance on faces is 16 millionths rounded down to the $2^{42}$ grid. On nonedges it is this tolerance divided by 250, rounded down. The directed routine charges all tolerances before returning a lower endpoint. For each graph the 25 vertex, 231 nonedge and 46 face terms are summed as Python integers. The smallest accepted lower bound is $1072299891010089/2^{42}>243.8127603$.

The XZ stream contains JSON. The label strings follow the ordered high and mixed residual files, with an empty string for a graph retained. The price integers have scale $2^{26}$. The layout is seven rows of 13 factors, seven angle coefficients, then 15 nonnegative pressure coefficients per unordered color pair and 14 signed transfer coefficients per pair of unordered pairs. For $u\le v$ the index is $v(v+1)/2+u$. The transfer index is 28 times the endpoint index plus the opposite-pair index. The supplied transfers happen to depend only on the latter, so the repeated rows compress well. The numerical search interpolated smaller tables and optimized colors by single-vertex changes. This search is outside the proof.

## Checking the rest

[finish.py](finish.py) takes the exact two output files, checks their concatenated digest, then numbers the 4,063 rows in file order starting at zero, high first. Each matrix and tree is matched only to its corresponding cyclic word. The graph numbers in these two new bundles are local to this list. After checking both sets and disjointness the driver compares the exact remaining lines, including the original identifiers, to [high](../run/high_left.txt) and [mixed](../run/mixed_left.txt).

The [wide-grid proof](../fast/README.md) uses the single degree-13, 16-column format at scale $2^{22}$. Just eight former medium-grid records survive the color filter. Zero padding, rescaling and the new interval comparisons allow use of the same verifier for all 2,888 records. The minimum accepted numerator is $34313595641358813$ on scale $2^{47}$.

The matrix stream stores 2,888 little-endian unsigned 16-bit indices, 209 one-byte shifts per record, then four byte planes of 32-bit unsigned integers in coefficient-major order. Decode $z$ by $(z\mathbin{\mathrm{>>}}1)\mathbin{\mathrm{xor}}(-(z\mathbin{\mathrm{and}}1))$ on 32 bits. The first 208 shifts apply to 25-entry columns of the 13 factors in degree-major order. The last applies to the 370 remaining coefficients. Restore the powers of two and transpose each factor to the ordinary vertex-major layout. The [existing checker](../fast/check.cpp) verifies the resulting signed 32-bit arrays directly.

The tree stream uses the [ordinary adaptive format](../cells/README.md#input-and-cover) with the same local numbering. The [original checker](../cells/check.py) verifies the entire cover. The minimum accepted numerator is $1072300250905750$ on scale $2^{42}$.

Singular-vector coordinates, dropping small columns and rounding different columns to different precisions were used to find short proposals. Every new array is checked from scratch, so no numerical stability of the original certificate under these changes is assumed. The common endpoint is 1,038 triangulations. Subsequent proofs remain necessary.
