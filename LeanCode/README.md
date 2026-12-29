# LeanCode

The Lean code of the verification: the checkers with their soundness theorems, the search over the
triangulations, and the analytic part of the proof. The folder is the source directory of three
Lake libraries; the module `T25.Final` is the file `T25/Final.lean`.

| Path | Contents |
| --- | --- |
| [T25](T25) | The proof of the theorem for 25 points. The folder holds 814 modules with 88,425 lines: definitions, soundness theorems, the analytic arguments, and the certificates with little data. All modules lie in this one folder, and the name of a module begins with the name of its topic; the table below lists the topics. The 13,377 data modules of the certificates are modules of the same library. They are stored in [Certificates](../Certificates), and [Certificates/unpack.py](../Certificates/unpack.py) writes them into this folder. |
| [CAP](CAP) | Checkers and soundness theorems that are not specific to twenty-five points, from the library Lean4CAP: packed arithmetic (`Core`), interval arithmetic (`Interval`) and positive semidefinite matrices (`PSD`). 12 files with 2,622 lines. |
| [CAPNumeral](CAPNumeral) | The notation `hex% "…"` for large natural numbers. It is an elaborator; it only produces `Nat` literals, and the kernel checks every statement about them. The comment in `Hex.lean` that Lake compiles this library to native code describes a possible setting (`precompileModules`); here it is not set, and Lean interprets the reader. |

The proof ends in [Showcase_WithProofs.lean](../Showcase_WithProofs.lean), which derives the
theorem `Thomson25.thomson_25_points` from two theorems of the library: `T25.thomson25` of
[T25/Final.lean](T25/Final.lean), which contains the critical point, the unique minimizer, its energy
and its symmetry group, and `T25.Shape.polyhedron` of [T25/Polyhedron.lean](T25/Polyhedron.lean) on the
convex hull.

A checker is a function with values in `Bool` that computes with natural numbers and integers. A
certificate is accepted by a theorem `check data = true := by decide +kernel`, which the Lean
kernel proves by evaluating the checker; the soundness theorem of the checker turns this into a
mathematical statement. The elaborators `hex%`, `hexb%` and `packed` only write number literals and
definitions, which the kernel checks like every other term. No file uses `native_decide`, `sorry` or an
additional axiom.

## Chains of the search

A search with many branches at once has thousands of rounds, and the state between two rounds consists of
numbers with up to 2 MB together. These states are not stored in the repository. The command `lane_chain` of
[T25/LaneChainM.lean](T25/LaneChainM.lean) runs the search while Lean compiles the file, cuts it into
parts of at most 35 rounds (18 rounds in the modules that import
[T25/LaneChainP.lean](T25/LaneChainP.lean): less memory, a little more time), and writes one theorem for
each part: *started in this state, the loop reaches that state after so many rounds*. The kernel proves
every one of these theorems by carrying out the rounds again. The program that computes the states is not trusted: a wrong state would make the
theorem of its part false, and the kernel would reject it.

## The modules of T25

The sections are those of
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf). The
second column gives the number of the modules that are stored in this folder.

| Modules | Number | Topic |
| --- | ---: | --- |
| `Model`, `Minimizer`, `Stationary`, `RefStatement` | 4 | Sections 1 to 3. Configurations, the energy, the family $X(p)$ and the statement of the theorem (`T25.Thm25`); existence of a minimizer (`T25.exists_minimizer`) and the equations of equilibrium (`T25.stationary_of_minimizes`). |
| `Ref…` (without `RefStatement`), `TabClose` | 44 | Sections 4 and 12. The critical point with 100 decimal places (`T25.S06_proof`) and its uniqueness (`T25.Ref.critical_unique`), the inner products of $X$ (`T25.Ref.pairs`), the symmetry group (`T25.Critical.symmetries`), the alignment of two configurations (`T25.Ref.align`), and the comparison of a minimizer with a model. |
| `Harmonic`, `Zonal…` | 5 | Section 5. Legendre polynomials, the addition theorem for spherical harmonics, and the lower bounds for sums over all pairs of points. |
| `Two…` | 132 | Sections 5 and 6. Bounds with marked points: the least distance (`T25.Two.s07`), contacts are edges of the hull (`T25.Two.s11`), the distance of the supporting planes from the centre (`T25.Two.s19`), with the checkers for these inequalities. |
| `Hull…` (without `HullCert…`, `HullParts`, `HullsRest`), `Geometry…`, `Global…`, `Physical…`, `Mask` | 53 | Section 6. The convex hull as a triangulation of the sphere: faces, cyclic order of the neighbours, angle sums and Euler's formula. |
| `Fan…` | 29 | Section 6. The lemmas on an edge and its opposite pair (`T25.S14_of`, `T25.S23_of`, `T25.S24a_of`, `T25.S24c_of`). |
| `Interface`, `KnownAll`, `Basics` | 3 | Section 6. The statements `S07` to `S24c` on a minimizer that the rest of the proof uses, and the theorem `T25.known` that collects them. |
| `Face…` | 61 | Section 7. The energy bound for a fixed triangulation (`T25.Face.hull_bound`), and the lower bounds for the function of one face on a grid (`T25.Face.tabs`). |
| `Class…`, `Eight…`, `BelowNine` | 46 | Section 8. The energy bound for all triangulations with given numbers of vertices of each degree (`T25.Cls.class_bound`, `T25.C8.class_bound`), and the bound eight for the degrees (`T25.C8.below_nine`). |
| `Gen…` | 70 | Sections 8 and 9. The certificates for the single classes (`GenK…`, `GenP…`), the search with its soundness theorems (`T25.Gen.runs_sound`, `T25.GenW.runs_sound`), the results for the smaller classes (`GenC…`, `GenE…`), and the reader of compressed data (`GenText…`). |
| `Lane…`, `Ln…` | 53 | Section 9. The search with up to 2,048 branches at once: the arithmetic in lanes, one round of the search and its soundness, chains of rounds (`LaneChainK`, `LaneChainM`, `LaneChainP`), and the theorems that lead from the end of a chain to a class (`T25.Lane.roots_okP`, `T25.Lane.Eight.roots8_ok`); the frames of the single classes (`Ln…`). |
| `Fin…` (without `Final`), `RuleNine` | 14 | Section 10. The test with nine labels for many triangulations at once. |
| `HullCert…`, `Cl…` | 17 | Sections 10 and 11. The bounds for a single triangulation: the test with nine labels (`T25.HC9.TabOK.none`), numbers for the sides (`T25.HC1.no_hulls`), and trees over the sets of long edges (`T25.HC1.hull_tree`); the lists of the single classes (`Cl…`). |
| `FL25`, `Near…`, `One…`, `Cov…`, `StepRad` | 166 | Section 11. The list of the 248 triangulations that remain (`T25.FL25`), one file `NearH<k>` for each of the 122 triangulations among them that are treated by a tree, bounds for one triangulation with prescribed intervals for its edges (`T25.One.piece_sound`), and the trees that divide the intervals (`T25.Tab.nearAt_of_tree`). |
| `Ball…`, `List…`, `B35T…`, `B45T…`, `End…`, `Cell…`, `Cn…`, `Cp…`, `Cs…`, `CopyMix`, `Shell…`, `Tr…`, `LiftForm`, `PackPsd…`, `RgnX` | 106 | Section 12. The balls around the four models: the nearest copy (`T25.Glue.exists_near`), shells (`T25.Start.shell_stepS`) and shells that are cut by hyperplanes (`T25.Start.shell_coreW`), cells (`T25.Ref.Cell.leafN_sound`), the ball around the minimizer (`T25.EndX.end_ball`), and the conclusion (`T25.Balls45.main`). |
| `Main…`, `HullParts`, `HullsRest`, `Rows`, `Final`, `Lib` | 8 | Section 13. The assembly of the proof (`T25.thomson25_of`, `T25.thomson25`). `Lib` lists the modules of Mathlib that the library imports. |
| `PolyhedronDefs`, `Polyhedron`, `HexBig` | 3 | Section 14. The definitions of the statement that concern the polyhedron, and the faces of the convex hull (`T25.Shape.polyhedron`). `HexBig` reads very long hexadecimal numbers. |

## Names in the comments

The comments of the files use the following names.

| Name | Meaning |
| --- | --- |
| `S06`, `S07`, …, `S24c` | The statements that connect the parts of the proof, defined in [T25/Interface.lean](T25/Interface.lean) and [T25/RefStatement.lean](T25/RefStatement.lean). The text uses the same names. |
| `A02` to `A41`, `C01` to `C10`, `D03` to `D06`, `T01` | The numbers of the lemmas, the certificates, the definitions and the tables in an earlier version of the text, called the blueprint in the comments. In the names of the search, `C00`, `C10`, … are classes instead: see below. |
| the reference configuration, the critical configuration | The configuration $X(p)$ of the theorem at the critical point. |
| table, model, 6066, 429, 9050, optimum | A table is a list of 25 points with integer coordinates. The four models of the text are the tables with the names 6066, 429, 9050 and optimum; the last one is $X(p)$, rounded. The numbers only come from the programs that found the configurations. |
| contact, long, short | Two points are in contact if their distance is at most $0.94$. An edge of the convex hull is short if its end points are in contact, and long otherwise. |
| hull, row | A hull is a triangulation of the sphere with 25 vertices, the convex hull of a minimizer whose faces are cut into triangles. A row is one of the 248 triangulations of the list `T25.FL25`, with the numbers `h0` to `h247`. |
| class | The set of the triangulations with $n_4$ vertices of degree four and $n_7$ vertices of degree seven. The digits in the name of a module are these two numbers: `LnCv13…` treats the class with $n_4=1$ and $n_7=3$. Names with an `E` or a `P` and three digits, as `LnE211…`, belong to the classes with one vertex of degree eight, and the last digit is the number of these vertices. The letters around the digits only name the price table. |
| lane, unit, link | A lane is the part of a large number that belongs to one branch of a search. A unit is a part of a search with a file of its own, and a link is a part of a unit that is checked in one theorem. |
| token, pool, live | A token is one step of a stored search, a pool holds the starting triangulations of the lanes, and a lane is live as long as its branch is not finished. |
| piece, box, leaf | A box prescribes an interval for the inner product of each edge of a triangulation. A piece is an energy bound on a box, and a leaf is the end of a branch in a tree of boxes. |
| copy | A model after an orthogonal map and a relabelling of its points. |
| `T25.Open` | The hypotheses of an intermediate theorem. All of them are proved: [T25/Final.lean](T25/Final.lean) inserts the proofs and has no hypothesis. |
| `Hull27` | The name of a namespace with general lemmas on the triangulation of the hull. Its statements are for 25 points. |
| `T25/All.lean`, `T25/End.lean` in `Interface`; `BallLeaves.lean`; `TrM.lean`; `RefFrame.lean`; `OneRow*.lean`; `TwoWit.lean`; `Challenge.lean` | Names of files of an earlier version. The contents are now in `T25/KnownAll.lean`; `T25/BallGen.lean`; `T25/TrS3.lean`; `T25/List45Link.lean` (the bounds 8.329, 8.311, 8.315 and 8.315 for the four models); `T25/NearH<k>.lean`; `T25/TwoExpose.lean` (`exposed_or`); `Showcase.lean`. |
| `work/…`, `tables4r35.json`, `tables4r45.json` and other programs and files | The programs that computed the certificates and wrote the data modules, and their inputs. They are not part of this repository, and nothing in the verification depends on them. |
