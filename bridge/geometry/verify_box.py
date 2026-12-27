"""Two 69-chord boxes with opposite diagonal prices. Uses the proved local cutoffs."""
from pathlib import Path
from itertools import combinations
from fractions import Fraction as Q
import argparse
import json
import lzma
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from lens.check import A, U, words, require
from arcglobal.entry import price, points, pairs as affine_pairs

SCALE = 2**42
CASES = {"candidate.xz": (50, False), "arbitrary.xz": (45, True)}


def input_data(data):
    width, eps, raw, beta, hinges = (data[key] for key in ("width", "tolerance", "raw", "beta", "hinges"))
    require(type(width) is int and 0 < width < 100 and type(eps) is int)
    require(len(raw) == 9826 and all(type(z) is int for z in raw))
    require(len(hinges) == 69 and all(len(row) == 21 and all(type(z) is int for z in row) for row in hinges))
    require(len(beta) == 2 and all(type(v) is int and 0 <= v < SCALE for v in beta))
    word = words()[60]
    nb = word.split(",")
    pairs = list(combinations(range(25), 2))
    require(pairs == list(affine_pairs))
    order = sorted(range(300), key=lambda k: chr(97 + pairs[k][1]) not in nb[pairs[k][0]])
    ref = points(0)[0].tolist()
    box = []
    for k in order[:69]:
        i, j = pairs[k]
        length = 1000 * (2 - 2 * sum(a * b for a, b in zip(ref[i], ref[j]))).sqrt()
        lo = 5 * int((float(length.mid()) - width) / 5)
        hi = 5 * (1 + int((float(length.mid()) + width) / 5))
        require(lo < length - width and hi > length + width)
        box.extend([max(580, lo), min(1175, hi)])
    constant = A(0)
    coeff = [A(0) for _ in pairs]
    for label, weight in enumerate(beta):
        c, v, tau = price(label)
        constant += weight * (c - tau)
        coeff = [x + weight * y for x, y in zip(coeff, v)]
    # All projection entries in this block are in units of 2^-42.
    upper = int(float(constant.mid())) + 2
    require(upper - 4 < constant < upper)
    values = []
    for k in order:
        x = coeff[k]
        v = round(float(x.mid()))
        require(abs(x - v) < 1)
        values.append(v)
    change = [0]
    if data.get("virtual"):
        from bridge.geometry.support import plan
        disabled, lower = plan(width, expected=([pairs[k] for k in order[:69]], box))
        for e in disabled:
            i = 13 * 25 * 24 + 25 + 29 * e
            require(raw[i:i + 15] == [0] * 15, "pressure on a virtual diagonal")
        change = [1] + lower
    stream = [word, eps] + box + change + [z for row in hinges for z in row] + [upper] + values + raw
    return " ".join(map(str, stream))


def check(file):
    data = json.loads(lzma.decompress(file.read_bytes()))
    if file.name in CASES:
        require((data["width"], data.get("virtual", False)) == CASES[file.name])
    stream = input_data(data)
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work) / "check"
        subprocess.run(["g++", "-std=c++20", "-O3", "-march=native", HERE / "proof.cpp", "-o", exe], check=True)
        result = subprocess.check_output([exe], input=stream, text=True)
    low, faces, non, ablation, linear = map(int, result.split())
    margin = Q(low, SCALE) - U
    print("Arbitrary labels." if data.get("virtual") else "Map 60.",
          "Width", data["width"], "thousandths. Numerator", low,
          "margin", float(margin), "visits", faces, non, flush=True)
    require(margin > 0)
    print("Deleting all diagonal prices gives a score at most", ablation, "/ 2^42.",
          "Margin", float(Q(ablation, SCALE) - U))
    print("Deleting only the one-sided squares gives a score at most", linear, "/ 2^42.",
          "Margin", float(Q(linear, SCALE) - U))
    require(Q(ablation, SCALE) < U)
    require(Q(linear, SCALE) < U)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", type=Path, nargs="*", default=[HERE / k for k in CASES])
    for file in parser.parse_args().files:
        check(file)
