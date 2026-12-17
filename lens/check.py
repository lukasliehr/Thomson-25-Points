"""Outer exclusion on every domain of a binary length cover."""

from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse, io, lzma, sys, subprocess
import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
from anchors.balls import Mat, A, dot, require, eye

U = Q("243.8127603")


def words():
    return {
        int(i): w
        for i, w in map(str.split, (ROOT / "refined/left.txt").read_text().splitlines())
    }


def decode(blob, width=9903):
    header, raw = lzma.decompress(blob).split(b"\n\n", 1)
    y = np.frombuffer(raw, dtype=np.uint8).reshape(4, -1)
    a = np.ascontiguousarray(y.T).view("<u4").reshape(-1, width)
    deltas = (a >> 1) ^ (np.uint32(0) - (a & 1))
    d = (
        np.cumsum(deltas.astype("uint64"), axis=0, dtype=np.uint64)
        .astype("<u4")
        .view("<i4")
    )
    return io.StringIO(header.decode("ascii") + "\n"), iter(d)


def orientation(row):
    x = [[A(int(v)) / 10**9 for v in p] for p in row[2:77].reshape(25, 3)]
    y = []
    for p in x:
        n = dot(p, p).sqrt()
        require(n > A(".99"), "empty row")
        y.append([v / n for v in p])
    return Mat(y)


def case(key, i, w, row, bounds, X=None, H=None, extra=None):
    b, tol = map(int, row[:2])
    if H is None:
        if X is None:
            X = orientation(row)
        G = X.transpose() * X
        H = X * G.inv() * X.transpose()
    labels = w.split(",")
    pairs = sorted(
        [(j, k) for j in range(25) for k in range(j + 1, 25)],
        key=lambda e: chr(97 + e[1]) not in labels[e[0]],
    )
    coef = []
    for j, k in pairs:
        s = round(float(H[j, k]) * 10**9)
        require(abs(H[j, k] - A(s) / 10**9) < A("5.1e-10"), "projection rounding")
        coef.append(s)
    line = " ".join(
        map(str, [key, i, w, b, tol] + coef + [j for z in bounds for j in z])
    )
    if extra is not None:
        line += " " + " ".join(
            map(str, [len(extra)] + [v for rec in extra for v in rec])
        )
    return i, b, tol, X, line.encode() + b"\n" + row[77:].tobytes()


def load_table(path, subset=None):
    header, rows = decode(path.read_bytes())
    all_words = words()
    if subset is not None:
        all_words = {i: all_words[i] for i in subset}
    cases = {}

    def visit(i, w, key, box):
        tag = header.readline().split()
        if tag == ["L"]:
            cases[key] = case(key, i, w, next(rows), box)
            return
        require(len(tag) == 3 and tag[0] == "S" and len(key) < 100, "bad split")
        e, t = map(int, tag[1:])
        require(0 <= e < 69, "edge")
        a, b = box[e]
        require(a < t < b, "interior cut")
        for side, limits in enumerate([(a, t), (t, b)]):
            child = box.copy()
            child[e] = limits
            visit(i, w, key + str(side), child)

    while all_words:
        i = int(header.readline())
        require(i in all_words, "map coverage")
        visit(i, all_words.pop(i), str(i) + "_", [(580, 1175)] * 69)
    require(not header.read() and next(rows, None) is None, "trailing data")
    return cases


def radius(X, s):
    B = X.transpose() * X
    m = sum(v * v for v in (B - eye(3) * (A(25) / 3)).entries()).sqrt()
    p = A(s.numerator) / s.denominator
    require(0 < p < 2 and m < 2, "small center")
    lower = A(25) / 3 - A(".1934") - p
    a = A(25) / 3 - A(".817") * m
    d = (
        p
        + ((A(".274") + m + A(".817") * p) ** 2 + p**2 / 3)
        / (lower.sqrt() + a.sqrt()) ** 2
    ).sqrt()
    return d


def replay(cases, exe, jobs):
    keys = sorted(cases)
    with TemporaryDirectory() as d:

        def run(j):
            ids = keys[j::jobs]
            f = Path(d) / str(j)
            f.write_bytes(b"".join(cases[i][-1] for i in ids))
            out = subprocess.check_output([exe, f], text=True).splitlines()
            require(len(out) == len(ids), "incomplete")
            ans = {}
            for key, line in zip(ids, out):
                k, i, b, m, tol, _, vis = line.split()
                b = int(b)
                m = int(m)
                require(k == key and (int(i), b, int(tol)) == cases[key][:3], "header")
                q = (U - Q(m, 2**42)) * Q(10**5, b) + 600 * Q("5.1e-10")
                ans[key] = (q, m)
                print(line, flush=True)
            return ans

        result = {}
        with ThreadPoolExecutor(jobs) as pool:
            for a in pool.map(run, range(jobs)):
                result.update(a)
        return result


FINE = (
    ("fine1.xz", (59, 60, 1911, 13201257)),
    ("fine2.xz", (66, 1921, 1922, 2028, 2450, 2462, 13002487)),
    ("fine3.xz", (56, 57, 70, 73, 1320, 1912, 2047, 2464)),
)


def atlas(fine):
    spec = FINE if fine else (("shell.xz", tuple(sorted(words()))),)
    cases = {}
    seen = set()
    for name, ids in spec:
        require(
            not seen.intersection(ids) and len(ids) == len(set(ids)), "disjoint lists"
        )
        seen.update(ids)
        cases.update(load_table(HERE / name, ids))
    require(seen == set(words()) and len(seen) == 19, "all 19 maps")
    require(len(cases) == (1779 if fine else 142), "leaf count")
    return cases


def finish(cases, scores, fine):
    require(scores.keys() == cases.keys(), "complete replay")
    results = {key: radius(cases[key][3], v[0]) for key, v in scores.items()}
    bound = Q(".621" if fine else ".764")
    target = A(".819" if fine else ".911")
    for i in sorted(words()):
        keys = [key for key, v in cases.items() if v[0] == i]
        require(
            keys
            and all(scores[key][0] < bound and results[key] < target for key in keys),
            "global limits",
        )
        if fine and i in (59, 60):
            target0 = A(".808" if i == 60 else ".812")
            require(all(results[k] < target0 for k in keys), "two sharper radii")
        print(
            "map",
            i,
            len(keys),
            float(max(scores[key][0] for key in keys)),
            max(float(results[key]) for key in keys),
            flush=True,
        )
    print(
        "Verified",
        len(results),
        "domains. Squared projection below",
        bound,
        "and joint chord distance below",
        target,
        flush=True,
    )


def verify(fine, jobs):
    require(1 <= jobs <= 64 and sys.byteorder == "little", "machine")
    cases = atlas(fine)
    print("checking", len(cases), flush=True)
    with TemporaryDirectory() as d:
        exe = Path(d) / "price"
        subprocess.run(
            [
                "g++",
                "-std=c++20",
                "-march=native",
                "-O3",
                HERE / "price.cpp",
                "-o",
                exe,
            ],
            check=True,
        )
        scores = replay(cases, exe, jobs)
        finish(cases, scores, fine)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=5)
    p.add_argument(
        "--fine",
        action="store_true",
        help="Verify all 1,779 regions instead of the smaller cover.",
    )
    a = p.parse_args()
    verify(a.fine, a.jobs)
