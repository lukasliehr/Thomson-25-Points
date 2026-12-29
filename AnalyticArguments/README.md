# AnalyticArguments

The arguments of the proof.

| File | Contents |
| --- | --- |
| [analytic_arguments.pdf](analytic_arguments.pdf), [analytic_arguments.tex](analytic_arguments.tex) | The proof in the form that Lean verifies: the theorem, the plan of the proof, the statements that Lean takes from the certificates, and the arguments that lead from these statements to the theorem, with the names of their Lean theorems. |

The proof has a global and a local part. The global part shows that every minimizer lies, after an
orthogonal map and a relabelling of its points, near one of four explicit configurations, which are
called models. One of them is the configuration $X$ of the theorem, up to rounding. The local part
compares a minimizer with the nearest model and shows that it is congruent to $X$. Both parts rest on
certificates and on analytic arguments.

* Section 1 states the theorem, which is the statement of [Showcase.lean](../Showcase.lean).
  Section 2 describes the steps of the proof, says why twenty-five points are difficult, deduces the
  theorem from the steps, and explains what a certificate is.
* Section 3 shows that a minimizer exists and is in equilibrium. Section 4 treats the configuration
  of the theorem: the energy, as a function of the 24 parameters, has one critical point in a small
  box, the parameters and the energy have the stated 100 decimal places, and the only symmetry
  besides the identity is the reflection in a plane.
* Section 5 contains lower bounds for the energy from Legendre polynomials, with marked points and
  with the equations of equilibrium as additional identities. They show that all distances of a
  minimizer exceed $0.57$ and that there is no large empty cap.
* Section 6 describes the convex hull of a minimizer as a triangulation with 25 vertices, 69 edges
  and 46 faces. Every pair at a distance of at most $0.94$ is an edge, every supporting plane has a
  distance of more than $0.8$ from the centre, every cycle of three edges is a face, every vertex has
  at least four neighbours, and an edge and its opposite pair satisfy simple inequalities.
* Section 7 bounds the energy from below by a sum over the faces of the triangulation. The function
  of a face depends on its three sides only and is bounded on a grid.
* Sections 8 and 9 apply this bound to all triangulations with given numbers of vertices of each
  degree. No vertex has degree nine or more, at most one has degree eight, and 83 classes of
  triangulations remain. For most classes the bound also assigns a price to every vertex and limits
  the sum of the prices. The search of Section 9 builds the triangulations of a class face by face and
  carries out up to 2,048 branches at once, side by side in large numbers. Its lists have 478,922
  entries together.
* Section 10 excludes all but 278 of these entries by bounds with few numbers and by bounds for single
  triangulations. The 278 entries are 248 different triangulations.
* Section 11 excludes 126 of the 248 triangulations and treats the other 122 by dividing the ranges of
  their edges. The result is that a minimizer lies, after an orthogonal map and a relabelling, in a
  ball of radius $0.45$ around one of the four models, where configurations are regarded as points of
  $\mathbb{R}^{75}$.
* Section 12 examines the four balls. The nearest copy of a model gives linear inequalities for the
  displacement of a minimizer. With them, quadratic lower bounds for the energy show that a minimizer,
  aligned with the nearest model, lies in a small ball around $X$, and that every minimizer in the
  small ball is congruent to $X$.
  Section 13 joins the statements and completes the proof that every minimizer is congruent to $X$.
* Section 14 determines the faces of the convex hull of $X$. This statement needs no stored
  certificate.
* Section 15 describes the Lean files, lists the statements and the certificates with their theorems
  (Tables 14 and 15), and compares the proof with an earlier one that does not use Lean.

The note states the finite parts of the proof as certificates: for each it says what is asserted, and
Table 15 names the Lean theorems and the data. To compile the note:

```sh
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
```
