# Fixed-point matrix certificates for triangulated hulls

The proof here eliminates **75 of the 116 degree-5/6 triangulations**. On the separate 3,008-row census batch with no degree-four vertices, the transfer table, verified relabelings and additional matrix witnesses together eliminate **1,919 rows**. The [1,089 remaining rows](residual.txt) retain their original zero-based indices. No assertion about completeness of that batch is used by this checker.

## Replay

Run from the project directory on a little-endian host with Python, python-flint and a C++17 compiler supporting `__int128`. The checker regenerates all continuous bounds from formulas at each replay. The native verification decisions use only integers.

```sh
python -B fast/verify.py
python -B fast/reduce.py
```

The first command verifies [fullerenes.xz](fullerenes.xz) against the exact cyclic orders in [graphs/fullerenes.txt](../graphs/fullerenes.txt). The second command also verifies [stronger/third.json](../stronger/third.json), the 1,550 label witnesses in [stronger/high.txt](../stronger/high.txt), and [medium.xz](medium.xz). The full reduction includes the first command's mathematical checks. The other prerequisites are [marked pairs](../marked/README.md), [support heights](../fan/README.md), [the cofacial bound](../marked/EDGE_BOUND.md) and [graph-distance bounds](../joint/README.md).

[high.out.xz](high.out.xz) is the compressed original census batch. Pass `--input /path/to/high.out` to `fast/reduce.py` to require byte-for-byte identity up to a checked SHA-256 digest. The optional `--output` writes the checked numbered residue. The option `--join-only` skips the three continuous replays, assuming they were completed separately. The join still verifies the integer transfer sums, each encoded embedding and the residual list.

| Step on the 3,008 original rows | Additional exclusions | Remaining |
|---|---:|---:|
| [Transfer witnesses](../stronger/README.md) | 1,550 | 1,458 |
| Verified relabelings of the degree-5/6 cases | 50 | 1,408 |
| Additional degree-7 Legendre certificates | 319 | 1,089 |

The 3,008 rows include 105 with only degrees 5 and 6. The [mapping](mapping.csv) identifies all 105 in the independent 116-row census. Of these, 64 have one of the 75 verified certificates. Fourteen were already eliminated by the transfer table. Each permutation maps old vertex indices to new ones, encoded as letters starting at `a`. The verifier checks every cyclic order up to rotation with one common orientation sign. [match.py](match.py) recovers the mapping by trying all directed roots of degree five and both orientations.

The [degree-5/6 log](margins.csv) records the signed lower-bound numerator on scale \(2^{47}\) and the displayed margin relative to 243.8127603. The smallest certified margin exceeds 0.00106. The [medium log](high.csv) includes all attempted fits on scale \(2^{41}\). Of 3,008 raw witnesses, 1,814 passed the separate integer checker. We store only the 319 additional witnesses needed in the reduction. They were checked again after compression. The original log is a search statistic and the replayed compressed witnesses determine the exclusions. A nonpositive score gives no conclusion.

## The common inequality

Use the [angular and Legendre inequality](../graphs/README.md#turning-angular-identities-into-a-lower-bound) with degree \(L=7\) or \(13\). Each witness stores integer rows of \(Y_l\), vertex multipliers \(\lambda_i\) and five edge multipliers, divided by the scale \(S\). The pair coefficients are \(Z_l=Y_lY_l^T\). For each unordered pair put
\[
 g_{ij}(d)=\sum_{l=1}^L (Z_l)_{ij}P_l(1-d^2/2)-1/d .
\]
The proof requires an upper bound on this function on every nonedge and an upper bound on each face expression. For a face with corners \(i,j,k\), write \(a,b,c\) for opposite chord lengths and
\[
 s_i=\arcsin\frac{b^2+c^2-a^2}{bc\sqrt{4-a^2}} .
\]
The contribution at \(i\), with \(e=jk\), is
\[
 \tfrac12 g_{jk}(a)+\operatorname{sgn}(j-k)(a-.75)(p_e+r_e(a-.75))
 +s_i[\lambda_j+\lambda_k+u_e+5v_e(a-.83)_++5w_e(a-1)_+] .
\]
Here \(u_e,v_e,w_e\) are nonnegative. Subtract the 46 face and 231 nonedge upper bounds from \(2\pi\sum_i\lambda_i-\frac12\sum_l\operatorname{tr}Z_l\). The result is a lower bound for energy. This follows by the addition formula, cancellation across every edge, angle sums and the weak Delaunay sign, as in the linked proof. The nonedge lower endpoints for graph distances 2, 3, 4 and at least 5 are respectively .925, 1.20, 1.50 and 1.75. The covered side interval is [.58, 1.175].

## Reusing rigorous interpolation bounds

[tables.py](tables.py) uses 112-bit Arb arithmetic to generate a single table for a fixed choice of \(L\). It depends only on the geometry and the basis. A separate [integer program](verify.h) evaluates the same table with different signed multipliers on every graph.

| Parameter | Medium | Wide |
|---|---:|---:|
| Legendre degree | 7 | 13 |
| Columns per Gram factor | 8 | 16 |
| Side knots | 25 | 61 |
| Subintervals per nonedge range | 24 | 72 |
| Retained corner rows | 14,874 | 209,389 |
| Intersections for the radius constraint | 5,857 | 36,403 |
| Witness scale \(S\) | \(2^{18}\) | \(2^{22}\) |
| Table scale \(Q\) | \(2^{23}\) | \(2^{25}\) |

### Univariate terms

On each subinterval use the local parameter \(x\in[0,1]\), with \(d\) affine in \(x\). For every basis term \(f(d)\), the numerator \(df(d)\) has degree at most \(2L+1\). In this degree take the ratio of each Bernstein coefficient of the numerator to the corresponding coefficient of \(d\). Each denominator is positive. The ratios bound the quotient by nonnegativity of the Bernstein basis. For a signed sum, combine the individual ratios by linearity **before** maximizing.

For a face's univariate part use linear interpolation at the side knots. Bound its interpolation error by applying the same procedure to \(f\) minus that linear function. Put the positive part of this error allowance on both endpoints and use the larger allowance where two intervals meet.

### Angular terms

Write \(A=a^2,B=b^2,C=c^2\) and
\[
 D_t=2(AB+BC+CA)-A^2-B^2-C^2-tABC,\qquad D=D_1.
\]
The circumradius constraint is \(D_{1/.607^2}\ge0\). The program rejects a rectangular cell only if an interval mean-value expansion gives a negative upper bound for this expression. On each retained cell it verifies \(D>0\).

Let \(I\) be interpolation from the eight corners, linear in each side separately. For any one of the basis terms \(F\) on a cell of widths \(h_j\),
\[
 F\le IF+\sum_j\frac{h_j^2}{8}\max(0,\sup(-\partial_{jj}F)).
\]
This follows from the one-dimensional second-derivative error bound by successively interpolating in each variable. The interpolation weights are nonnegative and sum to one. The knots include both breakpoints .83 and 1. The proof uses the polynomial branch of each positive part extending from that cell.

To use only nonnegative angular coefficients, put \(d_i=\lambda_j+\lambda_k+u_e\) and \(z=\max(0,-\min_i d_i)\). Expand \(\sum d_i s_i\) as \(z(-\sum s_i)+\sum(d_i+z)s_i\). The ten basis terms are \(-\sum s_i\), the three \(s_i\), and the six products of \(s_i\) with either positive part times five. Add the above error allowance to every corner, taking the maximum over its incident cells.

For the derivatives in \(a\), set
\[
 p=\frac{a(B+C-A)}{4-A},\quad k=\frac{a(2(B+C-A)-BC)}{D}.
\]
The three first derivatives are \(u/\sqrt D\) with \(u=p-2a,(A+B-C)/a,(A+C-B)/a\) respectively. The second derivatives are \((u'-ku)/\sqrt D\). The derivative of the sum is \(p/\sqrt D\). These formulas, the product rule and cyclic permutations give all required bounds. For the radius test the negative second derivative of \(D_t\) is \(12A+2tBC-4(B+C)\).

### Clipping to the circumradius condition

Apply the same interpolation bound to \(D_{1/.607^2}\). Write \(C_v\) for the resulting upper value at corner \(v\), and \(F_v\) for the total face upper value. At a feasible point the interpolation weights satisfy
\[
 \rho_v\ge0,\quad \sum\rho_v=1,\quad \sum\rho_v C_v\ge0.
\]
Hence the upper bound \(\sum\rho_v F_v\) is at most the maximum over vertices of this clipped simplex. Each vertex is either a feasible corner or the intersection between a corner \(p\) with \(C_p\ge0\) and one \(q\) with \(C_q<0\). The latter gives weight \(C_p/(C_p-C_q)\) to \(q\). We round this weight **up** to a multiple of \(1/1024\). If \(F_q\ge F_p\) this increases the result, and otherwise the already tested \(F_p\) is sufficient. The program builds the union of such pairs from every retained cell.

### Rounding and ranges

The verifier rounds each scaled dot product to the nearest multiple of \(1/S\) and charges its absolute discrepancy using \(|P_l|\le1\). It evaluates the trace directly. For angular terms all table entries are upward-rounded and their multipliers are nonnegative. For signed univariate terms and \(2\pi\), a stored integer \(y\) satisfies \(y-2\le Qx\le y\), so a negative multiplier costs at most two additional units times its absolute value. The side calculation includes this allowance twice, for both endpoint and error. The rounding allowances enter the bound before the exact comparison with 243.8127603.

The checked ranges give row norms at most 2, absolute vertex and edge multipliers at most 2, absolute dot products at most 4 and absolute table entries at most 8, in unscaled units. Each side uses at most 16 terms for the value and 16 for the interpolation error, so its contribution has absolute value below \(1025SQ\). An angular multiplier is at most 10, giving at most \(800SQ\) over ten terms. Each total corner value is therefore smaller than \(4096SQ\le2^{59}\) in absolute value. Before interpolation between two corners the code divides each integer upward by 1024, avoiding overflow when multiplying by the integer weights. Its \((x+1023)/1024\) with truncation toward zero is an upper bound for either sign. The energy accumulator and comparison use 128-bit integers.

## Continuing the search

The [numbered residue](residual.txt) can be processed independently. The following commands are for a fresh machine, run from the project directory. The optional search needs NumPy in addition to the checker dependencies.

```sh
python -B fast/campaign.py fast/residual.txt work-wide --numbered --wide --jobs 2
python -B fast/verify.py --coarse --bundle work-wide/medium.xz --words work-wide/source.txt
python -B fast/verify.py --bundle work-wide/wide.xz --words work-wide/source.txt
```

A bundle is created only if its stage has successful witnesses. Skip the corresponding verification command when there is no bundle. The default stage uses degree 7. The `--wide` flag escalates the cases that remain to degree 13. The completed wide campaign on these 1,089 rows and the further refinements are recorded in the [global accounting](../PROGRESS.md). Additional results should be subtracted only after checking against their input words.

* Use `--numbered` for space-separated integer IDs and cyclic words. Without it the program reads `plantri -a` rows beginning with 25 and uses the zero-based line number.
* Repeat the same command with the same output directory to resume. Complete numerical fits of the expected byte length are reused. Every included fit is checked again. `--refit` restarts numerical fitting. New source lists need separate directories. The unchecked fit functions do not contribute to any proof until the independent verifier passes.
* To reuse a degree-7 run, pass `--seeds /path/to/previous/fits-medium`. File names are decimal graph IDs. Each file contains 1,770 little-endian 32-bit integers in row-major order, scaled by \(2^{18}\). These represent \(7\times25\times8\) factor entries, 25 vertex multipliers and \(69\times5\) edge prices in increasing endpoint order. Preserve the IDs and cyclic orders when taking a subset. Without this option the solver generates new initial vectors. The `--vector` flag requests GCC's preference for 512-bit vectors on compatible x86 hosts.
* `--steps` controls the medium iteration schedule. `--wide-steps` controls iterations per active-set update, default 370. The output files include `source.txt`, integer bound numerators in `medium.csv` and `wide.csv`, and the ordered survivor list `unresolved.txt`.
* The 3,008 medium fits used `--steps 235`. They averaged roughly 89 ms of local CPU time per case, including integer checks, under simultaneous load. The fullerenes used longer fits of degree 13, typically several CPU seconds per case. These are local timings. They exclude one-time table generation and compilation.

The untrusted [medium optimizer](medium.cpp) and [wide optimizer](exp.cpp) search the Gram factors and angular multipliers by L-BFGS. They progressively add nearly active support points. The wider fit has 16 columns per factor and uses a nonnegative hinge multiplier on each of the two side-length breakpoints. [pack.py](pack.py) applies optional SVD rotations and rounding before the exact check. Re-running the numerical optimization can give different bounds.

For a new census output, `python -B fast/campaign.py high.out work-medium --jobs 2` builds an independent set of medium witnesses. [build_high.py](build_high.py) is the extraction tool for the fixed 3,008-row input only. Give it the original `high.out`, the medium fit directory, and an existing destination directory. It selects the incremental cases after the supplied transfer and relabeling stages. It checks every fit and every compressed replacement and retains the original integer vector when compression loses the exclusion.

### Record format

Each XZ stream expands into a concatenation of records. A record contains the signed 32-bit ID, the integer 162, the 162 bytes of the exact cyclic word, then the signed 32-bit factor and multiplier arrays described above, all integers little-endian. The wide dimensions are \(13\times25\times16\), 25 and \(69\times5\), with scale \(2^{22}\). The graph reader checks distinct neighbors, mutual incidence, consistency around oriented triangles, the two opposite orientations of every edge, connectedness and the counts of faces and edges. The fast proof, independent of all solver choices, uses [records.py](records.py), [verify.py](verify.py), [tables.py](tables.py), [graph.h](graph.h), [verify.h](verify.h) and [check.cpp](check.cpp).
