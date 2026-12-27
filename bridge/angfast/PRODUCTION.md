# Search, compress and replay a map or branch

The [joint inequality](README.md) can be used at any root of an existing
[closing search](../../closing/search/search.py), including one whose two
children have very different progress. The compressor takes the source
tree as a source of cuts and trial parameters. The resulting archive
contains its own witnesses and is checked from its own cuts. An archive
whose root is a proper subtree proves a **conditional** statement only.

Use the proof host with AVX-512, g++ with C++20, the
[directed-rounding requirements](../speed/README.md), Python and the
[search dependencies](../../requirements-search.txt). Run from the
project root and use project-specific scratch directories. Each command
below is a single-process coordinator with at most one active numerical
child. The compiler and numerical processes inherit its CPU affinity.

~~~sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
p=bridge/angfast/production.py
~~~

## Select input

Run **one** plan command per work directory. The directory must be empty
or new. Planning records the root, checks the ancestor cuts, prepares
independent groups and builds the solver and checker. The ordinary source
directory is read only.

**Compress a completed part of a larger source tree.** The source
directory contains files named 56_.node, 56_0.node, and so forth, and a
.raw file at every leaf. The first example selects five lower children
from map 56. This is the 2,741-leaf experiment in [the table](README.md#reductions-on-fixed-domains).

~~~sh
python -B "$p" plan WORK --source SOURCE/w56 --node 56_00000 --group 120
~~~

**Combine a partially closed tree with fresh search on the remainder.**
Take the source at a normal checkpoint. Every open branch must have its
.raw start and no .node. An internal .node contains `S edge threshold`,
a closed one starts with `L`. The shape and open starts are recorded
at planning time. The old closed .raw files are needed until their
respective jobs finish. Keep the source directory in place and unchanged
until the run completes.

~~~sh
python -B "$p" plan WORK --source SOURCE/w56 --node 56_ --allow-open --group 120 --depth 4
~~~

**Start from the projection partition.** Each old projection leaf gives
a fresh job with an initial fitted vector. All its inequalities must be
established anew. On map 60 this produces 544 independent initial jobs.
Use `--lens-depth K` to keep at most K further splits from the chosen
root and average the descendant factors. The node suffix follows the
projection tree in this mode.

~~~sh
python -B "$p" plan WORK --lens --node 60_ --depth 4
~~~

**Start from the complete side domain with fresh splits.** This begins
with one job. After the first job commits, open descendants can run
independently. The projection files supply the reference assignments
and starting coefficients.

~~~sh
python -B "$p" plan WORK --node 1912_ --depth 4
~~~

The grouping threshold is a limit on the number of old leaves per
initial closed job. It has no effect on a fresh job. The depth is the
maximum number of **additional** generations attempted per fresh job.
Reaching it creates continuations, with no numerical conclusion. Depth
4 gives at most 16 terminal boxes before checkpointing. Increasing that
number reduces startup costs but can delay parallel work and restart.

The option `--short` restricts the initial domain on 59 and 60 by the
[separate integer comparisons](../stress/README.md). The option
`--support` uses the [global support theorem](../../globalplus/SUPPORT.md)
to replace the face circumradius limit .607 by .584. Use the same switch
with the standalone archive replay for these witnesses. On 59,
`--lens --paired 5` uses five successive pairs of cuts on parents invariant
under its order-two automorphism. The [coverage argument](../../finish/README.md)
accounts for the omitted fourth child. Conventional subdivision resumes
on the first mixed child. Projection witnesses are averaged only for
initialization, and each actual comparison is checked from scratch.

## Run and resume

~~~sh
python -B "$p" run WORK --watch
python -B "$p" status WORK
~~~

The run option `--breadth` visits shorter keys first and keeps a heap of
the current frontier. Each worker reads each published completion at most
once before the final status check. This assumes committed records are
immutable while a search is running. It affects discovery order only.

To run in parallel, start the same run command under one CPU binding per
worker. For example, on a host where CPU 29 is assigned to this search,
one worker can be launched as follows.

~~~sh
taskset -c 29 chrt --idle 0 nice -n 15 python -B "$p" run WORK --watch
~~~

All workers use the same local filesystem with Linux advisory locking.
A worker holds an exclusive lock per job and only operates on that job.
A lock is released by the kernel on process exit. The `--watch` option
keeps workers available while others may create new tasks. Without it
a worker returns when no ready task can be claimed. Neither option
schedules background processes. `--limit N` stops after N jobs and
`--hours H` limits the time to start more jobs, with a default of 24
hours. A job already in progress can finish. `--only KEY` selects one
ready job by the name printed by status.

A completed job writes its prospective child inputs and its compressed
witnesses first. It commits a small JSON record by atomic rename last.
Only committed records make continuations visible. The same run command
resumes a stopped search. A stopped worker may leave a disposable
directory in WORK/tmp. The committed tree is in WORK/done. The other
directories hold seeds, locks, plans and diagnostics. The `pending`
count includes claimed but unfinished tasks, and can rise after a
fresh subdivision. Only a count of zero permits final packing.

The default group settings were used for the map 56 pilot. As an
optional adjustment, `ROOT=46` on a run command gives fresh jobs the
same initial joint-fitting budget as closed jobs. The default for fresh
jobs is 34. Use `--eps 1` for tight leaves, already the default. This
is the verifier's allowance in millionths and does not change the
acceptance threshold. Search tuning is described in
[SEARCH.md](SEARCH.md). Do not rebuild WORK/solver or WORK/combined
while a worker is using those binaries. With all workers stopped, the
command `python -B "$p" build WORK` regenerates both from the current
sources. This also handles a plan made with `--no-build`.

## Pack and verify

~~~sh
python -B "$p" pack WORK RESULT.n25
python -B bridge/angfast/archive.py RESULT.n25
~~~

Packing traverses the completed tree, streams the members into a temporary
file and replays the **entire** file. Only a successful replay publishes
the new destination. The second command replays independently using
a newly built verifier. The archive needs the mathematical prerequisites,
reference formulas and source code from this repository. It does not need
the original .raw files, optimizer, queue or earlier numerical decisions.

The stream begins with the ASCII line `N25-Angular-1` and one JSON
line giving the map, root node, ancestor cuts, reference assignments,
cutoffs and initial cut tree. The subsequent records have an unsigned
little-endian 64-bit byte count followed by an XZ-compressed JSON member.
All child references are visited in left-to-right depth-first order.
The root domain of an empty suffix is the full product of 69 closed
[580,1175] intervals, in thousandths. Each ancestor triple gives the
edge number, interior cut and side bit with 1 for the upper side. Every
subsequent split preserves *both* closed children. A terminal record
holds the parameters of an [individual comparison](README.md#a-kink-in-the-shared-edge-transfer)
or names a continuation at that exact node. Replay reconstructs every
box from the stream and requires a strict comparison on every genuine
leaf. No unverified open branch, missing continuation, or trailing member
is accepted.

The archive format stores all projection assignments once in the header.
Missing diagonal arrays and missing angular arrays represent zero
coefficients. The mathematical domain of every leaf is determined by
the ancestor and child cuts. Neither a worker log nor a stored score
can reduce it.

## Updating the local theorem

[cutoffs.py](cutoffs.py) registers the thresholds currently justified by
the local theorem in units of \(10^{-5}\). An optional
`plan --cutoffs FILE.json` accepts a dictionary with keys `0`, `1`,
`429`, `6066` and positive integer values no greater than those proved
for the corresponding references. A future increase requires proving
the new implication and updating the registered table. The `BASE`
dictionary must stay unchanged, since it is the interpretation of old
packets without explicit thresholds. New workspaces and archives record
their cutoffs. The fitter and the verifier use those same values.
Changing the theorem does not retroactively relax a previous archive.

## Failure handling

The optimizer may occasionally report the special score 100 when its
sampling code cannot find an admissible maximum. This carries no
geometric conclusion. The worker discards that proposal. It also
discards nonfinite numerical trials. The packet converter limits fitted
parameters to the admissible coefficient ranges **before** quantization.
The verifier independently checks those ranges on its actual inputs.
Clipping a proposed coefficient can lose the inequality, so the complete
directed test must still pass.

A rejected interior leaf becomes a continuation and remains open.
A rejected unsplit proposal receives a more conservative fit. The worker
can also fall back on the original leaf witnesses for a closed source
group. If necessary it opens two smaller jobs. Verification of an
existing archive never repairs or changes its data.

The optional `--feedback` setting at planning time builds a separate
diagnostic executable. If a candidate comparison fails, this tool
returns the verifier's admissible sample attaining its largest
encountered score on each face. These 46 triangles are included
in a renewed fit. On an unsuccessful retry the search can force a
cut through the empirical spread even if its own score looked
positive. This avoids long series of unrelated bisections at a
missed maximum. Only the standard verifier accepts a new inequality.

For a read-only breakdown of fresh and inherited tasks, run
`python -B bridge/angfast/progress.py WORK`. The remaining dyadic mass
assigns equal weight to the two children of each split. It measures the
fraction left under that choice of branch probabilities, with the selected
root having mass one. It is neither geometric volume nor an estimate of
the remaining running time. A live snapshot can include work that finishes
while the files are being read.

## Parallel replay

For a process assigned several CPUs on Linux, `pack` and the independent
archive checker accept the same optional `--jobs` and `--batch-size`
arguments. The default is one worker and eight packets per batch.
For example, when four processors are available to the verifier, use

~~~sh
python -B bridge/angfast/production.py pack WORK RESULT.n25 --jobs 4
python -B bridge/angfast/archive.py RESULT.n25 --jobs 4
~~~

Both commands verify the entire archive. The parent reads the members in
the stored order, reconstructs the exact domains, and submits fixed-size
batches to independent checker processes. The queue retains at most twice
the number of workers in batches. The parent consumes the results in
traversal order, checks their count and identity against the original
packets, and requires strict positivity on every leaf. The output count
and minimum are independent of scheduling. The archive itself has no
machine-specific worker partition.

The worker processes inherit the CPU set from the parent, so supply a
multi-CPU affinity mask for this mode. This differs from the optimizer
queue above, where each invocation of `run` is intended for one CPU.
