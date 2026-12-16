# Optional coefficient search

The proofs use the JSON data in the parent directory. These scripts illustrate how to generate candidates with NumPy, SciPy, CVXPY and Clarabel. From the project root run

```sh
python marked/search/pair.py
python marked/search/edge.py
python marked/search/counts.py
```

The pair and edge searches solve second-order cone programs with sample points at the band endpoints, adding candidate minimizers of the continuous constraints after each solve. The counts search solves linear programs, with active triangle constraints added from a mesh. The outputs are `proposed_pair.json`, `proposed_edge_bound.json` and `proposed_density.json` alongside these scripts. The search programs leave all checked certificate files untouched.

The resulting data may vary with solver versions, tolerances and numerical libraries. To verify proposals without overwriting checked files, run the following from the project root.

```sh
cd marked
python - <<'PY'
import json
from pathlib import Path
import check, edge_bound, density

def load(stem):
    return json.loads(Path('search/proposed_' + stem + '.json').read_text())

check.check(load('pair'))
edge_bound.verify(load('edge_bound'))
for row in load('density'):
    density.verify(row)
PY
```

These checks use the geometric arguments in the parent directory. The last two also require the covering lemma checked by `fan/cover.py`.
