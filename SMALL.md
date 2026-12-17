# Compact reduction for 25 points

This is the smaller replay option. It reduces the search for a global Thomson minimizer to 11,389 triangulations using three shared color tables. It also checks structural restrictions, including [three-connectivity and the degree-three bound](short/README.md) for the short graph. It does not settle the global problem. The compact continuation reaches 25 triangulations. The full project reaches 19 and also checks an independent global energy bracket.

The current replay environment uses CPython 3.12.3, NumPy, python-flint, GCC and G++ on Linux. Run from this directory. The supplied scratch path must be new.

```bash
sha256sum --quiet -c SHA256SUMS
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
bash engine/first.sh /tmp/thomson25-small 12
```

The mathematical argument starts with the feasible upper bound in [local](local/README.md). [Marked pairs](marked/README.md), [support heights](fan/README.md), [the cofacial bound](marked/EDGE_BOUND.md), [four-connectivity](valence/README.md), [separators](separators/README.md), [edge counts](marked/DENSITY.md) and [two rings](census/README.md) justify the graph search. The [graph-distance](joint/README.md) and [short-graph](link/README.md) results give independent restrictions. The [generation proof](engine/README.md) explains the complete census and its lookahead. The [two tables](bulk/README.md) and [third table](stronger/README.md) give the continuous inequalities used here. Every rejection after the structural tests is by integer arithmetic applied to an allowed coloring.

The generation step emits 41,309 rows from 345,352,840 priced maps. [first.py](engine/first.py) checks all 513 parts against [the ledger](run/census.json). It verifies the third table and the 1,550 assignments for the branch without a four, then checks all assignments for the other branch. The [result](run/small.log) leaves 1,458 and 9,931 rows. Fresh output is written to `residual/high.txt` and `residual/mixed.txt` in the scratch directory. The words are cyclic adjacency lists. The integers in the two files are separate namespaces.

In the compact archive, references in module notes to the later proof, optional experiments and larger bundles concern the full distribution. The compact replay needs none of those inputs.
