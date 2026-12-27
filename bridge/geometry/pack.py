"""Pack a native map-60 fit. The checker recomputes all numerical inequalities."""
import argparse
import json
import lzma
from pathlib import Path
import numpy as np
from verify_box import check, SCALE

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("folder", type=Path)
parser.add_argument("width", type=int)
parser.add_argument("tolerance", type=int)
parser.add_argument("--virtual", action="store_true")
args = parser.parse_args()
name = str(args.folder / f"w{args.width}")
x = np.fromfile(name + "_m1")
prices = np.fromfile(name + "_m1.prices")[:69 * 8].reshape(69, 8)
params = np.loadtxt(name + ".edges")[:, 1:]
params[:, 8:11] *= 1 - 1e-10
cmd = dict(width=args.width, tolerance=args.tolerance, virtual=args.virtual, raw=np.rint(x[:9826] * 2**26).astype(int).tolist(),
           beta=np.rint(x[9826:9828] * SCALE).astype(int).tolist(),
           hinges=np.rint(np.column_stack([params, prices]) * SCALE).astype(int).tolist())
file = Path(name + ".xz")
file.write_bytes(lzma.compress(json.dumps(cmd, separators=(",", ":")).encode()))
check(file)
