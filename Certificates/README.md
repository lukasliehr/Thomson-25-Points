# Certificates

The computational part of the proof consists of the statements that
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf) calls
certificates. Each of them is established by exact data on which the Lean kernel evaluates a
checker. The checkers and the theorems that derive a mathematical statement from an accepted check
are in [LeanCode](../LeanCode). The data are 13,377 further Lean modules in 88 compressed
archives. With 1733 MB they are too large for the repository itself, so they are the files of its
release `certificates`. This folder holds the SHA-256 of all archives and of all Lean modules, and the
program that fetches, checks and unpacks the archives.

The modules are modules of the Lake library `T25`. The file `<Name>.lean` in an archive
`<Part>-<family>.tar.xz` is the module `T25.<Name>`, and Lean needs it as
`LeanCode/T25/<Name>.lean`; the program [unpack.py](unpack.py) writes these files. The archives only sort
the modules, and the name of a module is unique.

| Part | Statement | Modules | MB | Main theorems |
| --- | --- | ---: | ---: | --- |
| `Grid` | Tables of lower bounds for the angles of a spherical triangle and for the other functions of a face at the nodes of grids of edge lengths. All energy bounds for triangulations use them (Section 7) | 11 | 2.5 | `T25.Face.tabs`, `T25.Face.cred_sound` |
| `Classes` | Energy bounds for all triangulations with given numbers of vertices of each degree. They exclude the triangulations with a vertex of degree nine or more or with two vertices of degree eight (files `Eight…`), they exclude regions of classes at once (files `GenKR…`), and they give the prices for the search in the other classes (files `GenK…`, `GenKv…`; Section 8) | 1,114 | 5.1 | `T25.C8.below_nine`, `T25.two_eights`, `T25.GenKR0066.shut` and the same theorem for the other regions |
| `Search` | The searches. The files `GenC…` and `GenE…` treat the smaller classes with one branch or four branches at a time, the files `LnCv…` and `LnE…` treat the 47 largest classes with up to 2,048 branches at once. The files `GenP…` and `GenPE…` contain the prices for the classes with one vertex of degree eight, and `GenCv…` the prices in the form that the search uses (Sections 8 and 9) | 3,395 | 132.6 | `T25.Gen.C00.among`, `T25.Gen.E001.search` and the same theorems for the other classes |
| `Hulls` | The 478,922 entries that the searches leave: the lists (files `ClC…` for the classes without, `ClE…` for those with a vertex of degree eight), the tables with nine labels (files `FinQ…`), and the bounds for single triangulations (files `HullCertPN…`, `HullCertPO…`, `HullCertPS…`, `HullCertPL…`; the remaining files `HullCert…` contain functions that several of these bounds share). They exclude all but 278 entries, which are 248 different triangulations (Section 10) | 925 | 85.5 | `T25.Cl.C00.done`, `T25.Cl.E001.shut` and the same theorems for the other classes |
| `Pieces` | The trees of boxes for 122 of the 248 triangulations that remain. The files `NearV<k>P<i>` contain pieces, which are bounds for the triangulation with the number $k$ with prescribed intervals for the edges, and the files `NearV<k>T<i>` the parts of its tree; `OneOutT` contains a table that all pieces share (Section 11) | 6,386 | 1474.3 | `T25.Near.NearV4.valley` and the same theorem for the other triangulations |
| `Neighbourhoods` | The balls around the four models: quadratic lower bounds for the energy on the shells (files `Cmplib…`, `Shlib…`), on the cells in the soft directions with the copies of the models that they use (files `Bllib…`), and on the ball around $X$ (files `CmpXpolish…`). The digits are only the names of the tables (Section 12) | 1,546 | 33.2 | `T25.Balls45.s6066`, `T25.Balls45.s429`, `T25.Balls45.s9050`, `T25.Balls45.sX` and `b6066`, `b429`, `bX`, `T25.EndX.end_ball` |

The sections are those of
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf). A
*triangulation* is a triangulation of the sphere with 25 vertices, 69 edges and 46 faces; the
convex hull of a global minimizer of the energy gives one, after its faces have been cut into
triangles. The *class* of a triangulation is given by its numbers of vertices of degree four, of degree
seven and of degree eight. The certificates for the critical point, for the distances and for the
supporting planes (Sections 4 to 6) have their data in the modules of
[LeanCode/T25](../LeanCode/T25).

The third column gives the number of modules, the fourth the size of the archives. An archive
`<Part>-<family>.tar.xz` contains the modules whose names begin with `<family>`. A large family is divided
into the archives `<Part>-<family>-01.tar.xz`, `<Part>-<family>-02.tar.xz` and so on.

## Data modules

A data module contains natural numbers, most of them in hexadecimal notation (`hex% "…"`) or as text over
an alphabet of 64 characters (`packed "…"`), definitions that arrange them, and theorems that the Lean kernel
proves by evaluating a checker on the data: theorems of the form
`check data = true := by decide +kernel`. Some modules contain only data, and the theorems are in
other modules of their family. The files of a search with many branches at once contain the starting
triangulations and the numbers of rounds; the command `lane_chain` writes their theorems (see
[LeanCode/README.md](../LeanCode/README.md)). All data modules were written by programs. The header of a
module often names its program; the programs are not part of this repository, and nothing in the
verification depends on them: Lean checks the modules as they are.

The unpacked modules have 5388 MB, the 88 archives 1733 MB. The largest archive is
`Search-GenE.tar.xz` with 55 MB.

## Unpacking

Lean needs the data modules as `.lean` files in `LeanCode/T25`. From the root of the repository:

```sh
python3 Certificates/unpack.py
```

The program looks for the archives in the folder `Certificates/archives`. It downloads those that are not
there with the GitHub command line program (`gh release download certificates`); without `gh`, download the
files of the release in a browser and put them into this folder. Before it unpacks anything, it compares every
archive with [ARCHIVES.sha256](ARCHIVES.sha256), and it stops if one is missing or differs. Then it writes the
modules into `LeanCode/T25` and compares all 14,205 modules of the three libraries with
[MANIFEST.sha256](MANIFEST.sha256), which lists the SHA-256 of every module, a data module in its unpacked form.
It needs Python 3 with xz support and, for the download, `gh` (after `gh auth login`).

```sh
python3 Certificates/unpack.py --from DIR   # the archives lie in the folder DIR
python3 Certificates/unpack.py --check      # only compare the modules with the manifest
python3 Certificates/unpack.py --clean      # remove the unpacked modules again
```

On Linux the comparison can also be made from the root of the repository by
`sha256sum --quiet -c Certificates/MANIFEST.sha256`. The file
[LeanCode/T25/.gitignore](../LeanCode/T25/.gitignore) keeps the unpacked modules out of the
repository.
