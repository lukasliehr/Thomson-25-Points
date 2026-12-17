"""Bound the minimum of the four normalized projection errors over all labelings."""

from pathlib import Path
import argparse, subprocess, sys, lzma, json
from tempfile import TemporaryDirectory
from functools import lru_cache
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lens.check import U, A, Mat, Q, HERE, case, decode, replay, words, require, radius
from arcglobal.entry import price, points, LIMITS

from lens import gram

LABELS = (0, 1, 429, 6066)


@lru_cache(maxsize=4)
def projector(label):
    require(label in LABELS, "label")
    price(label)
    M = points(label)[0]
    return (M * (M.transpose() * M).inv() * M.transpose()).tolist()


def load(path, ids, domains=None, constraints=None):
    header, rows = decode(path.read_bytes(), 9842)
    all_words = words()
    cases = {}
    thresholds = {}
    for i in sorted(ids):
        require(int(header.readline()) == i, "word")
        bases = []
        matches = []
        for _ in range(14):
            label, letters = header.readline().split()
            label = int(label)
            P = projector(label)
            matches.append((label, letters))
            perm = [ord(c) - 97 for c in letters]
            require(sorted(perm) == list(range(25)), "permutation")
            bases.append((Mat([[P[a][b] for b in perm] for a in perm]), LIMITS[label]))

        def visit(key, box):
            tag = header.readline().split()
            if tag == ["L"]:
                r = next(rows)
                w = list(map(int, r[2:16]))
                total = sum(w)
                require(min(w) >= 0 and total > 0, "nonnegative weights")
                H = Mat(25, 25)
                a = 0
                for (B, t), u in zip(bases, w):
                    if u:
                        H += B * (A(u) / total)
                        a += t * u
                thresholds[key] = Q(a, 100000 * total)
                if constraints is not None and key in constraints:
                    constraints[key] = gram.lower(
                        all_words[i], box, H, r, constraints[key]
                    )
                if domains is not None:
                    domains[key] = {
                        "map": i,
                        "leaf": key,
                        "b": int(r[0]),
                        "cuts": [
                            (j, l, u)
                            for j, (l, u) in enumerate(box)
                            if (l, u) != (580, 1175)
                        ],
                        "matches": [(x, y, z) for (x, y), z in zip(matches, w) if z],
                    }
                row = np.concatenate((r[:2], np.zeros(75, dtype="<i4"), r[16:]))
                cases[key] = case(key, i, all_words[i], row, box, H=H)
                return
            require(len(tag) == 3 and tag[0] == "S" and len(key) < 100, "bad split")
            e, t = map(int, tag[1:])
            require(0 <= e < 69, "edge")
            l, h = box[e]
            require(l < t < h, "proper split")
            for side, limits in enumerate([(l, t), (t, h)]):
                child = box.copy()
                child[e] = limits
                visit(key + str(side), child)

        visit(f"{i}_", [(580, 1175)] * 69)
    require(not header.read() and next(rows, None) is None, "trailing data")
    return cases, thresholds


def run(path, ids, jobs, exe, expected, frontier):
    require(sys.byteorder == "little" and 1 <= jobs <= 64, "machine")
    boxes = {} if frontier is not None else None
    constraints = gram.certificates() if 73 in ids else {}
    cases, limits = load(path, ids, boxes, constraints)
    require(constraints.keys() <= cases.keys(), "Gram domains")
    require(len(cases) == len(expected) and cases.keys() == limits.keys(), "coverage")
    print(path.name, len(cases), flush=True)
    records = {k: int(n) for k, n in zip(sorted(cases), expected)}
    if exe is not None:
        replayed = replay(cases, exe, jobs)
        require({k: m for k, (_, m) in replayed.items()} == records, "numerator ledger")
    factors = {}
    for k, m in records.items():
        b = cases[k][1]
        q = (U - Q(m, 2**42)) * Q(10**5, b) + 600 * Q("5.1e-10")
        factors[k] = q / limits[k]
        if k in constraints:
            require(
                q > limits[k] and constraints[k] > A(q.numerator) / q.denominator,
                ("Gram bound", k),
            )
            continue
        if q > limits[k] and frontier is not None:
            row = boxes[k]
            row.update(numerator=m, normalized_bound=str(factors[k]))
            frontier.append(row)
    for i in sorted(ids):
        keys = [k for k in records if cases[k][0] == i]
        hi = max(keys, key=factors.get)
        print("map", i, len(keys), "factor", float(factors[hi]), hi, flush=True)
    return (
        max(factors.values()),
        sum(v <= 0 for v in factors.values()),
        sum(v <= 1 for v in factors.values()) + len(constraints),
    )


def comparison(stage, jobs, exe, output=None):
    ids = set(words())
    require(len(ids) == 19 and {59, 60, 73} <= ids, "map list")
    specs = {
        "standard": ("union.xz", ids - {59, 60, 73}, "7.885", ".969", 761, 0, 0),
        "hard": ("hard.xz", {73}, "7.721", ".959", 5035, 2450, 2796),
        "tight": ("tighter.xz", {59, 60}, "5.898", ".836", 1537, 0, 0),
    }
    data = np.frombuffer(
        lzma.decompress((HERE / "bounds.xz").read_bytes()), dtype="<i8"
    )
    done = set()
    frontier = []
    for name, (file, group, limit, distance, n, negative, closed) in specs.items():
        expected, data = data[:n], data[n:]
        require(len(expected) == n, "incomplete ledger")
        if stage not in ("all", name):
            continue
        hi, n0, n1 = run(HERE / file, group, jobs, exe, expected, frontier)
        require(
            hi < Q(limit) and (n0, n1) == (negative, closed),
            "normalized projection limits",
        )
        for label in LABELS:
            s = Q(limit) * Q(LIMITS[label], 100000)
            require(radius(points(label)[0], s) < A(distance), "distance limit")
        print(
            name,
            len(group),
            "maps. Normalized error below",
            limit,
            "joint distance below",
            distance,
            "open",
            n - n1,
            flush=True,
        )
        require(not done.intersection(group), "repeated map")
        done.update(group)
    require(len(data) == 0, "extra ledger entries")
    from lens.filter import group

    groups = group(frontier)
    print("Chart intersections", 8 * len(frontier), "distinct input boxes", len(groups))
    encoded = "".join(json.dumps(row, separators=(",", ":")) + "\n" for row in frontier)
    if stage == "all":
        require(done == ids, "global domain")
        require(
            encoded.encode("ascii")
            == lzma.decompress((HERE / "open.jsonl.xz").read_bytes()),
            "export mismatch",
        )
        require(len(frontier) == 4537 and len(groups) == 24624, "remaining regions")
        print("19 maps, 7333 regions, 2796 closed, 4537 remaining.")
    if exe is None:
        print(
            "Inspection only. Integer inequalities were read from the ledger and have not been verified by this run."
        )
    else:
        print("Integer inequalities verified for", stage)
    if output is not None:
        with output.open("x") as stream:
            stream.write(encoded)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=5)
    p.add_argument(
        "--stage",
        choices=("all", "standard", "hard", "tight"),
        default="all",
        help="Restrict to a subset of maps for a partial replay.",
    )
    p.add_argument(
        "--inspect",
        action="store_true",
        help="Read the stored bounds without running the integer verifier.",
    )
    p.add_argument(
        "--frontier",
        type=Path,
        help="New JSON Lines file to receive the open length regions and exact bounds.",
    )
    a = p.parse_args()
    if a.inspect:
        comparison(a.stage, a.jobs, None, a.frontier)
    else:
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
            comparison(a.stage, a.jobs, exe, a.frontier)
