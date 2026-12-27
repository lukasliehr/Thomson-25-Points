# Thomson problem on the two-sphere for 25 points

The [candidate](local/README.md#theorem) uniquely minimizes the Coulomb sum up to orthogonal transformations and relabeling. The minimum begins **243.8127602987657368684384**. See [the conclusion](finish/README.md#conclusion).

This distribution contains the mathematical arguments and inputs
for the [direct proof route](finish/README.md). The objective sums
the reciprocal Euclidean chord lengths over the 300 unordered pairs.
The [local theorem](local/README.md) specifies the candidate exactly.

Use a 64-bit little-endian Linux proof host with AVX-512F, GCC and
G++ with C++20 and signed 128-bit integers, Bash, GNU coreutils and
CPython 3.12. Run in the extracted directory with a fresh scratch path.
Preparatory installation requires the pinned packages or access to a
package mirror. Verification then runs offline.

~~~sh
sha256sum --strict --quiet -c SHA256SUMS
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
bash finish/direct.sh /tmp/thomson25-replay 12
~~~

The [driver](finish/direct.sh) rebuilds the verifier and the bundled
plantri 5.8 generator, regenerates and checks all 513 parts of the
census and checks the subsequent covers. The final ledger records
the number of terminal regions and the minimum lower numerator of
each last-stage word. The graph-generation argument and the analytic
bounds in the accompanying notes are essential parts of this
computer-assisted proof. Some intermediate programs print a partial result. The direct driver succeeds only with no surviving word for a different minimizing orbit.

The two largest archives in the original eight-shell calculation have
been reduced to the [required matrix inputs](bridge/cover/README.md).
Discovery programs, additional geometric reductions and earlier,
superseded proof data are omitted. Some links in historical notes refer
to these optional files in the full research tree.
