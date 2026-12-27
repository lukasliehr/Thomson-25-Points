# Certificates

The [analytic arguments](../AnalyticArguments/analytic_arguments.pdf) identify a critical orbit and reduce a hypothetical different minimizer to a collection of finite tests. This folder contains the inputs and the programs for those tests. The main entry point is [replay.sh](replay.sh).

## Contents

| Folder | Data and role | Main verification code |
|---|---|---|
| [Reference](Reference/) | Exact stereographic center, Cartesian coordinates, faces and tangent modes | [Local certificate](Verifier/local/check.py) |
| [Geometry](Geometry/) | Separation, exposed edges, supporting planes, separators, short chords and inertia | [Structural checks](Verifier/verify.py), [support](Verifier/globalplus/support.py), [inertia](Verifier/metricplus/inertia.py) |
| [Census](Census/) | Color tables, 513-part ledger and the residual cyclic words | [Generator](Verifier/engine/first.sh), [enumeration](Verifier/engine/enumerate.py), [final graph filters](Verifier/metricplus/finish.py) |
| [Neighborhoods](Neighborhoods/) | Reference comparisons, pair polynomials and Gram matrices on the local shells | [Two coordinates](Verifier/softplus/run.py), [closest chart](Verifier/arcglobal/run.py), [eight shells](Verifier/bridge/cover/check.py), [last intervals](Verifier/bridge/weak/outer.py) |
| [Exclusions](Exclusions/) | Earlier graph comparisons on 29,071 terminal regions and short-edge bounds for 59 and 60 | [Earlier covers](Verifier/finish/earlier.py), [two slabs](Verifier/bridge/stress/check.py) |
| [Final](Final/) | The [eleven complete trees](Final/data/) and their [ledger](Final/ledger.csv) | [Tree reader](Verifier/finish/cover.py), [final checker](Verifier/finish/check.py) |
| [Verifier](Verifier/) | The complete program tree, including the directed interval code, generator source and its [license](Verifier/engine/vendor/LICENSE-2.0.txt) | [Full driver](Verifier/finish/direct.sh) |
| [Records](Records/) | Transcript, original input manifest and SHA-256 digest of the standalone ZIP | [Complete clean replay](Records/completeClean.log) |

## Run the proof

The reference environment is little-endian 64-bit Linux, GCC and G++ 13.3 with C++20 and signed 128-bit integers, Bash, GNU coreutils, CPython 3.12.3, NumPy 2.5.5 and python-flint 0.9.0. The directed floating-point comparison needs x86-64 with AVX-512F. Use the supplied build flags. Fast math would invalidate the enclosures.

From the repository root, on the verification host, use a directory that does not already exist.

~~~bash
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -r Certificates/Verifier/requirements.txt
bash Certificates/replay.sh /tmp/thomson25-replay 12
~~~

The second argument selects the number of workers, from 1 to 16. BLAS and OpenMP are limited to one thread per process. After installation, the proof can run offline. The wrapper leaves the verified input tree in `proof/` and the regenerated graphs and compiler output in `run/` beneath the chosen directory.

### How the layout is restored

The numerical programs use relative paths. [unpack.py](unpack.py) restores this layout in a new directory without changing the bytes of any input. The [grouped manifest](MANIFEST.sha256) has 414 files. Every one maps to the identical byte sequence in the [original manifest](Records/standalone.sha256) of 558 files. The other 144 entries are Markdown notes and logs distributed with the [original ZIP](https://github.com/lukasliehr/Thomson-25-Points/releases/tag/v1.0.0). The complete research history is available at [research-archive](https://github.com/lukasliehr/Thomson-25-Points/tree/research-archive).

The first directory name is removed. `Reference/` is restored as `local/`, and `Final/` as `finish/`. Thus `Reference/center.txt` and `Verifier/local/check.py` become neighbors. The unpacker checks for duplicate names, path traversal, unexpected links, mismatched digests and missing inputs. It does not replace an existing destination.

To verify only the grouped files from the repository root, use

~~~bash
python3 Certificates/unpack.py --check
~~~

Alternatively, the grouped manifest alone can be checked with

~~~bash
(cd Certificates && sha256sum --strict --quiet -c MANIFEST.sha256)
~~~

These commands do not prove any numerical inequality.

### Inspect a single stage

After the wrapper has created its input tree, the following commands can also be run separately.

~~~bash
cd /tmp/thomson25-replay/proof
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python -B local/check.py
python -B finish/check.py --inspect
python -B finish/check.py --map 60 --jobs 12
python -B finish/check.py --complete --jobs 12
~~~

The first command checks the distinguished local minimum. Inspection walks the partitions and accounts for the rows. The third command verifies just the candidate word, assuming the preceding results. The last requires the complete final ledger and an empty remainder, also conditional on the previous stages. Use the wrapper for the entire implication.

## Reading the numbers

The objective is the sum over unordered pairs. An index refers to a particular [cyclic word](Exclusions/bridge/left.txt). The reference labels 0, 1, 429 and 6066 belong to the local comparisons and are a different numbering system.

The 513 parts of the graph computation consist of one high branch and 512 residues of the mixed branch. The [census ledger](Census/run/census.json) includes the accounting statistics and digests used to compare the fresh output. The ordered [high](Census/run/high_left.txt) and [mixed](Census/run/mixed_left.txt) residual lists contain 1,038 words in total. The earlier verifier consumes each of 1,027 excluded words exactly once.

The final [CSV](Final/ledger.csv) uses the following fields.

| Field | Meaning |
|---|---|
| `map` | ID of the cyclic word |
| `regions` | Number of terminal boxes in the complete cover |
| `least_numerator` | Minimum verified numerator over these boxes, with denominator $2^{42}$ |
| `circumradius_milli` | Limit for the Euclidean chord-triangle circumradius in thousandths |

The lower bound applies to the energy minus a weighted sum of projection excesses. The least numerator occurs on word 60 and satisfies

~~~math
10^7\cdot1072299859956018-2438127603\cdot2^{42}=1559671596288>0.
~~~

This excludes a minimizing orbit that misses all local tests. It does not give a positive energy gap to nearby perturbations of the minimizer.

Numbered pieces such as `60.n25.000` and `60.n25.001` form one stream. [The reader](Verifier/bridge/shards.py) checks consecutive suffixes and joins them in order. The [terminal list](Final/left.txt) is intentionally empty.

## Scope of verification

The argument uses the completeness of [plantri 5.8](Verifier/engine/vendor/plantri.c) and its splitting algorithm, the analytic justification of the extra pruning rules, and the interval arithmetic assumptions in the [paper](../AnalyticArguments/analytic_arguments.pdf). The source code and these arguments form the computer-assisted proof. The transcript documents a run. It is never an input to a numerical bound.

Some programs report which cases their own stage leaves open. A successful full driver ends with

~~~text
Remaining triangulations for a different orbit 0
All eleven words covered on 59362 regions.
Every minimizing configuration is in the candidate orbit, given the preceding theorems.
All stages passed. No triangulation remains for a different minimizing orbit.
~~~
