"""Generate proposed integer data for the five tests. The verifier is separate."""

import sys, json
from pathlib import Path
from common import run, mesh, np
from pair import sd
import colors, pent


def make(k):
    if k == 8:
        x = colors.run(mesh(0.005, 13), 8)
        x[:13] += 2e-8
        x[26:39] += 2e-8
        x[39:42] -= 5e-7
        x[42:44] -= [0.000019, 0.000032]
    elif k in (2, 3):
        L = 13 if k == 2 else 9
        x = sd(mesh(0.0075, 13)) if k == 2 else run(mesh(0.01, 9, base=True), 3)
        x[L] -= 0.000003
        x[L + 1 : L + 5] -= (
            [0.0010, 0.0016, 0.00044, 0.0014]
            if k == 2
            else [0.005, 0.004, 0.008, 0.008]
        )
    elif k in (51, 52):
        lo, hi = (0.58, 1.12) if k == 51 else (1.12, 1.256)
        x = pent.run(mesh(0.009, 9), 5, 5, lo, hi)[1]
        if np.max(abs(x[-2:])) > 1e-10:
            raise RuntimeError("unexpected active band multiplier")
        x = x[:-2]
        x[9] -= 0.000003
        x[10:14] -= [0.002, 0.0014, 0.004, 0.004]
    else:
        raise ValueError(k)
    return json.dumps(np.rint(x * 1e11).astype(int).tolist()) + "\n"


if __name__ == "__main__":
    dest = Path(sys.argv[1])
    dest.mkdir(exist_ok=True, parents=True)
    for k in [3, 51, 52, 2, 8]:
        candidate = make(k)
        name = "cert%d.json" % k
        (dest / ("proposed_" + name)).write_text(candidate)
        print(
            k,
            "matches stored data:",
            (Path(__file__).resolve().parents[1] / name).read_text() == candidate,
            flush=True,
        )
