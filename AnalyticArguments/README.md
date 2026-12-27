# Analytic arguments

**[Read the paper](analytic_arguments.pdf)** · [LaTeX source](analytic_arguments.tex) · [Verification guide](../Certificates/README.md)

The paper gives the theorem and the analytic implications used to prove it. Each numerical claim has a corresponding check. Longer derivations, including the bounds on arithmetic errors, are linked below at the fixed [research archive](https://github.com/lukasliehr/Thomson-25-Points/tree/research-archive). Those notes document individual stages. The conclusion of the complete argument is in Section 19.

## A reading guide

| Sections | Question | Numerical inputs |
|---|---|---|
| 1–2 | How is the minimizer specified exactly, and why is its quadrilateral flat? | [Reference](../Certificates/Reference/) |
| 3–4 | How do equilibrium and the feasible upper bound constrain every minimizing configuration? | [Geometry](../Certificates/Geometry/) |
| 5–6 | Which triangulations must be enumerated, and how is the census checked? | [Census](../Certificates/Census/) |
| 7–9 | How does closeness to any relabeled reference force entry into a local comparison? | [Planar comparisons](../Certificates/Neighborhoods/arcglobal/) |
| 10–12 | How can forty of the 47 displacement coordinates be eliminated from a quartic inequality? | [Pair polynomials](../Certificates/Neighborhoods/bridge/enlarge/tables/), [matrix certificates](../Certificates/Neighborhoods/bridge/weak/) |
| 13 | How can a local neighborhood be tested with a linear function of the inner products? | [Inertia](../Certificates/Geometry/metricplus/inertia.json), [projection cutoffs](../Certificates/Verifier/bridge/weak/limits.py) |
| 14–17 | How do angle sums and shared chords lead to rigorous bounds on boxes of lengths? | [Earlier covers](../Certificates/Exclusions/), [directed arithmetic](../Certificates/Verifier/bridge/speed/) |
| 18–19 | Why do the subdivisions account for every case, including a tie with the candidate? | [The last eleven words](../Certificates/Exclusions/bridge/left.txt), [final ledger](../Certificates/Final/ledger.csv) |

## Detailed arguments

* **The reference configuration.** The [local proof](https://github.com/lukasliehr/Thomson-25-Points/blob/research-archive/local/README.md) defines the tangent slice, computes a lower bound for the Hessian on it and proves the symmetry and supporting-plane statements.
* **Geometry.** The [marked-pair argument](https://github.com/lukasliehr/Thomson-25-Points/blob/research-archive/marked/README.md) uses equilibrium to strengthen separation and to prove exposure of short chords. The [support estimate](https://github.com/lukasliehr/Thomson-25-Points/blob/research-archive/globalplus/SUPPORT.md) bounds every face circumradius. The [graph-distance bounds](https://github.com/lukasliehr/Thomson-25-Points/blob/research-archive/joint/README.md) apply to nonedges.
* **Enumeration.** [Four-connectivity](https://github.com/lukasliehr/Thomson-25-Points/blob/research-archive/valence/README.md), [short separating cycles](https://github.com/lukasliehr/Thomson-25-Points/blob/research-archive/separators/README.md) and [two rings](https://github.com/lukasliehr/Thomson-25-Points/blob/research-archive/census/README.md) justify restrictions used by the [generator](https://github.com/lukasliehr/Thomson-25-Points/blob/research-archive/engine/README.md). The [universal tables](https://github.com/lukasliehr/Thomson-25-Points/blob/research-archive/bulk/README.md) and [later filters](https://github.com/lukasliehr/Thomson-25-Points/blob/research-archive/metricplus/README.md) reduce the census to 1,038 words.
* **Local tests.** The [two-dimensional covers](https://github.com/lukasliehr/Thomson-25-Points/blob/research-archive/softplus/README.md), [nearest-chart argument](https://github.com/lukasliehr/Thomson-25-Points/blob/research-archive/arcglobal/README.md) and [inertia estimate](https://github.com/lukasliehr/Thomson-25-Points/blob/research-archive/metricplus/INERTIA.md) supply the initial entry comparisons. The [quartic identities](https://github.com/lukasliehr/Thomson-25-Points/blob/research-archive/wide/README.md) and [eight shells](https://github.com/lukasliehr/Thomson-25-Points/blob/research-archive/bridge/cover/README.md) enlarge them.
* **Outer intervals.** The [Cartesian pair calculation](https://github.com/lukasliehr/Thomson-25-Points/blob/research-archive/bridge/enlarge/README.md) includes the treatment of approximate symmetries. [Seven explicit coordinates](https://github.com/lukasliehr/Thomson-25-Points/blob/research-archive/bridge/weak/README.md) and the [overlap of the two outer intervals](https://github.com/lukasliehr/Thomson-25-Points/blob/research-archive/bridge/weak/OUTER.md) give the final four cutoffs.
* **Exclusion.** The [angular identity](https://github.com/lukasliehr/Thomson-25-Points/blob/research-archive/graphs/README.md), [splines](https://github.com/lukasliehr/Thomson-25-Points/blob/research-archive/consistency/README.md), [opposite chords](https://github.com/lukasliehr/Thomson-25-Points/blob/research-archive/bridge/geometry/README.md) and [absolute values](https://github.com/lukasliehr/Thomson-25-Points/blob/research-archive/bridge/angfast/README.md) act on the same variables. The [directed verifier](https://github.com/lukasliehr/Thomson-25-Points/blob/research-archive/bridge/speed/README.md) and its [combined bounds](https://github.com/lukasliehr/Thomson-25-Points/blob/research-archive/bridge/speed/COMBINED.md) enclose the maxima. The [last comparison](https://github.com/lukasliehr/Thomson-25-Points/blob/research-archive/finish/README.md) explains the exact coverage and why the final inequality excludes a different minimizer.

## Typesetting

From this directory, with a standard TeX Live installation and Latin Modern fonts, run

~~~bash
pdflatex -halt-on-error analytic_arguments.tex
pdflatex -halt-on-error analytic_arguments.tex
~~~

The [figure](../Visualization/hull.png) is included in the repository. The mathematical verification is separate from typesetting.
