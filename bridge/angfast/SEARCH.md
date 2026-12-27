# Search methods and reproduction

Everything on this page is numerical discovery. The mathematical guarantee
comes from reconstructing the domain and checking every accepted terminal
box with [the simultaneous bound](README.md). Fractional scores can vary
with the compiler, the samples and the fitting history.

## Finding useful angular combinations

[adapt.py](adapt.py) generates a header in a disposable build directory
from the unmodified [fast search](../../closing/search/fine.h). It can
enable the [diagonal callbacks](../diagfast/diag.h), the
[angle callbacks](angle.h), or both. The optimizer keeps the existing
harmonic factors, spline prices, projection weights and smoothing.
Angular amplitudes occupy a short contiguous tail of the parameter
vector. On every selected triangle a table stores its response to all
the current directions, so an amplitude step requires only dot products
and matching gradient updates. The coarse maximum scan and off-grid
refinement use the same signed combination of corners and lengths as
the selected samples. The face evaluations omit directions with zero
local coefficients. At a full rescore the local maxima found by the
float search are evaluated in double precision.

For each face \(f\) form a vector \(y_f\) of its three corner angles, the
three signed lengths and, optionally, the three signed values
\(|r_e-k_e|\). Use the mean of the empirical distributions on the two
incident faces for \(k_e\). There is a fixed system
\(\sum_f A_f y_f=b\). This is vertex angle closure and two transfers
with opposite signs. The length-only version has 94 equations, and
including the absolute deviations gives 163. A single computed
realization fits the system exactly.

Collect the last few smooth-max distributions, and project their
empirical means onto this linear system. Use the recentered second moments
\(V_f\) plus a small diagonal regularization. For each distinguished face
\(h\) select \(w\) to make
\[
  \frac{\sum_{f\ne h} t_f(w)}{t_h(w)}
  \quad\text{small},\qquad
  t_f(w)=\sqrt{w^T A_f V_f A_f^T w}.
\]
If \(t_f\) were the standard deviations of consistent scalar marginals
on the exact system, the ratio would be at least one by the triangle
inequality in \(L^2\). The fitted marginals can give much less than
one. [directions.h](directions.h) starts with equal weights, then
reweights inversely with the other faces' standard deviations. Each
step maximizes a small generalized Rayleigh quotient. This uses a
Cholesky solve in the permitted coefficients and an eigenproblem of
order six or nine. No solver tolerance enters the proof.

With radius zero permit the three vertex rows of \(h\) and all transfer
rows of edges incident to them. Radius one also permits neighboring
vertices and their incident transfers. A wider neighborhood often gives
some extra gain, with higher fitting and rescore cost. When requested,
[mobile.h](mobile.h) allows a fitted adjustment of the three vertex,
three linear and three kink coefficients of the distinguished face,
with the required changes on the other faces. Its smooth absolute-value
approximation is used only in sampling. All coefficients are folded back
into the same unsmoothed form before export.

## Carrying a fit through a cut

A cold solve on a closed group samples up to eight old terminal witnesses
spread through its preorder. Their factor columns need not have the same
orientation. [seed.py](seed.py) averages each harmonic *Gram matrix*,
factors it afresh, and averages the linear parameters. A short spline fit
on the group root supplies sample marginals. The new families of prices
are fitted jointly from these.

Simply freezing the angular directions down an entire branch performed
poorly. For instance on 2464 at depth 8, six short fitting rounds with
a fixed family still needed all 80 original leaves, and 76 fell back
to the original parameters. The following update is used in
[warm.cpp](warm.cpp) and [directions.h](directions.h).

1. Restrict the samples and fit for three rounds from the parent's
   parameter vector. If the branch already closes, keep it.
2. Keep the angular knots. Estimate each inherited direction's amplitude
   in units of the new target deviation. Retain the strongest, with
   space reserved for new directions. Renormalize both the direction and
   the amplitude so their product is unchanged.
3. Move the offsets a fraction of the way toward the projected means.
   The projected means satisfy the linear equations, so this preserves
   the cancellation up to rounding. The checker always recomputes the
   true residual charge. Recompute new directions from the residual
   empirical distributions and prioritize those with high absolute
   deviation on their target compared with the other faces.
4. On each diagonal, blend the fitted axis and affine frame parameters
   toward the child fit. Translate intercepts to the old origin before
   blending, then normalize the axis. Keep the previous threshold and
   multipliers.
5. Converge the joint fit and give near misses another short pass.
   When starting a sibling restore the parent coefficients, selected
   samples, nonedge windows and additional price shapes.

The measured gains reported in [README.md](README.md#reductions-on-fixed-domains)
use this refocusing. Each branch witness is checked independently. The
warm parameters and score of its parent do not enter the verification.

## Controls

[production.py](production.py) supplies the following defaults. The
environment can override these search budgets. They have no effect on
the validity requirements of the verifier.

| Variable | Typical value | Meaning |
|---|---:|---|
| BASE / BASESTEPS | 15 / 130 | Rounds and quasi-Newton steps per preliminary spline fit on closed groups |
| ROOT / ROOTSTEPS | 46 / 190 | Joint rounds and steps at the root of a closed group |
| ROUND2 / STEP2 | 13 / 165 | Joint rounds and steps after a cut |
| ADJUST | 1 | Update shapes at every level, 0 to freeze |
| MIX / DIAGMIX | .33 / .12 | Fractions used in the two shape updates |
| DEG | 2 | 1 for linear length transfers only, 2 to include one absolute deviation per edge |
| RADIUS | 0 | Radius of the vertex set supporting each initial direction |
| REG | .000052 | Regularization of the empirical moment matrices |
| PROX | .0002 | Penalty on the change of scaled variables during one fit |
| GOAL | .00085 | Sampled target above the incumbent before verification |
| EXTRA / POLISH | 8 / .0015 | Extra rounds for scores within this distance of the goal |

Use the eight ordinary diagonal prices and the fixed threshold displacements
of .09 for production. The search also contains experiments with other
directions. The packet format accepts only the prices justified in
[the diagonal proof](../geometry/README.md). Neither a large sampled
score nor a missing sampled maximum certifies an empty region.

## Reproducing the numerical experiments

Use a fresh scratch directory on an AVX-512 proof host. The scripts run one
worker. They use the common graph and projection data and the three proved
short-edge restrictions on maps 59 and 60.

~~~sh
d=$(mktemp -d)
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python -B bridge/angfast/bench.py "$d" 2464 60 59 1911 1320 1912 --build
python -B bridge/angfast/path.py "$d" 2464 60 59 1911 1320 1912 --depth 21 --trials 2
python -B bridge/angfast/tree.py "$d" 60_d21 1320_d16 2464_d08 --trials 2
python -B bridge/angfast/subtree.py "$d"/{60_d21,1320_d16,2464_d08} --pack baseline --eps 2
~~~

The path generator follows the lower-scoring child, with the original
candidate selection and sliding rule. A path can finish at a different
depth on a different build. The benchmark mode numbers specify angular
degree, neighborhood radius, and number of diagonal prices. For instance
`2.0.8` uses the full local family with a knot and eight diagonal prices.

The following commands compare the two mixed strategies on these boxes.

~~~sh
export ADJUST=1 ROUND2=13 STEP2=165 ROOT=46 ROOTSTEPS=190 EXTRA=8
export POLISH=.0015 MIX=.33 DIAGMIX=.12 REG=.000052 PROX=.0002
python -B bridge/angfast/warm.py "$d" 60_d21 1320_d16 2464_d08 --build --tag extra
python -B bridge/angfast/subtree.py "$d"/{60_d21,1320_d16,2464_d08} --pack extra --eps 3
FRESH=1 python -B bridge/angfast/warm.py "$d" 60_d21 1320_d16 2464_d08 --tag direct
python -B bridge/angfast/subtree.py "$d"/{60_d21,1320_d16,2464_d08} --pack direct --eps 2
unset ADJUST ROUND2 STEP2 ROOT ROOTSTEPS EXTRA POLISH MIX DIAGMIX REG PROX
~~~

[subtree.py](subtree.py) reconstructs the complete cut tree from the
chosen root, obtains old parameters for unmodified leaves, and rejects
the entire result if any recomputed inequality fails. A separate
[postprocessing experiment](prune.py) starts from the saved internal
parameters of the old search. The production engine does not require
internal .raw files.

The following are the stronger fits that produced the two included
single-box proposals. They use the same arithmetic checks described in
[README.md](README.md#check-the-stored-results).

~~~sh
ROUNDS=58 STEPS=180 START=5e-5 PROX0=.03 ROUND2=85 STEP2=220 END2=4e-7 REG=.00008 \
  python -B bridge/angfast/bench.py "$d" 60:80 --build --tag b80 --diag --mobile --modes 2.1.8
ROUNDS=25 STEPS=205 START=4e-6 PROX0=.0005 ROUND2=145 STEP2=230 END2=2e-7 REG=.00011 \
  python -B bridge/angfast/bench.py "$d" 60:80 --fromtag b80 --tag b80test --diag --mobile --modes 2.0.8 2.1.8
ROUNDS=12 START=5e-6 PROX0=.0005 ROUND2=68 STEP2=200 END2=3e-7 REG=.00003 \
  python -B bridge/angfast/bench.py "$d" 60_d21 --tag deep --diag --mobile --modes 2.0.8
python -B bridge/angfast/packet.py "$d" 60_w80.b80test.2.1.8 --write --eps 6 --exact --build
python -B bridge/angfast/packet.py "$d" 60_d21.deep.2.0.8 --write --eps 15 --exact
~~~
