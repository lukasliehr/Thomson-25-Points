"""Resumable search for covers of the remaining maps. Discovery only.

Every region has to satisfy E > U or have normalized squared projection error at most one for some reference, which gives the
candidate orbit by the local theorem. The search starts from the whole domain of a map. All state is in the work directory, so
a stopped run can be started again. A finished map is written there as localID.xz only after lens/price.cpp accepts every region.

With --wide the balls have the larger radii of wide/, which are not completely proved yet. Covers found in this way belong there.
"""

from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from fractions import Fraction as Q
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import contextlib
import io
import lzma
import os
import shutil
import subprocess
import sys
import time
import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from lens import union
from lens.check import decode, words

WIDTH = 9842  # integers of a region: weight, tolerance, 14 ball weights and 9826 parameters
SCALE = 2**26
GOAL = 0.00035  # score of a closed region. The integer verifier loses about 47.5 times its tolerance.
CHUNK = 100  # processor seconds of one call of the walker
REPAIR = 0.0015  # goal for regions that the integer verifier rejected


def published(i):
    """The 14 labelled references of map i and the integer rows of its published regions"""
    name = "tighter.xz" if i in (59, 60) else "hard.xz" if i == 73 else "union.xz"
    header, rows = decode((ROOT / "lens" / name).read_bytes(), WIDTH)
    while True:
        j = int(header.readline())
        references = [header.readline().split() for _ in range(14)]
        leaves = []
        pending = 1
        while pending:
            if header.readline().split() == ["L"]:
                leaves.append(next(rows).copy())
                pending -= 1
            else:
                pending += 1
        if j == i:
            return references, leaves


def encode(rows):
    """Inverse of lens.check.decode: differences of consecutive rows, zigzag map and byte planes"""
    a = np.asarray(rows, dtype="<i4")
    d = a.copy()
    d[1:] = a[1:] - a[:-1]
    z = (d << 1) ^ (d >> 31)
    return z.astype("<u4").reshape(-1).view(np.uint8).reshape(-1, 4).T.tobytes()


class Map:
    """The search on one map. NAME.node and NAME.raw have the meaning given in walk.cpp."""

    def __init__(self, i, work, exe):
        self.i = i
        self.dir = work / f"w{i}"
        self.exe = exe
        self.word = words()[i]
        self.root = f"{i}_"
        self.references, self.leaves = published(i)
        self.file = self.dir / "references.txt"

    def walk(self, name, directory, seconds, goal=GOAL, **settings):
        command = [self.exe, directory, goal, seconds, self.word, name, self.file]
        env = {**os.environ, **settings}
        return subprocess.run(list(map(str, command)), capture_output=True, text=True, env=env).stdout

    def prepare(self):
        """References in the order of the walker and starting parameters for the whole domain"""
        if (self.dir / "ready").exists():
            return
        if self.dir.exists():
            shutil.rmtree(self.dir)
        self.dir.mkdir(parents=True)
        neighbours = self.word.split(",")
        pairs = [(j, k) for j in range(25) for k in range(j + 1, 25)]
        pairs.sort(key=lambda e: chr(97 + e[1]) not in neighbours[e[0]])
        with self.file.open("w") as out:
            for label, letters in self.references:
                H = np.array([[float(x.mid()) for x in row] for row in union.projector(int(label))])
                perm = [ord(c) - 97 for c in letters]
                entries = [22 - union.LIMITS[int(label)] / 1e5] + [H[perm[j], perm[k]] for j, k in pairs]
                print(*(f"{x:.17g}" for x in entries), file=out)

        # Try a few published certificates, also with small ball weights, and keep the best fit on the whole domain.
        starts = []
        for row in self.leaves[:: max(1, len(self.leaves) // 3)][:3]:
            w = row[2:16].astype(float)
            beta = row[0] / 1e5 * w / w.sum()
            starts += [np.concatenate((row[16:] / SCALE, c * beta)) for c in (1, 0.05)]

        def attempt(k):
            directory = self.dir / f"start{k}"
            directory.mkdir()
            starts[k].tofile(directory / f"{self.root}.raw")
            out = self.walk(self.root, directory, 600, SINGLE="1", TRIALS="1").split()
            return float(out[2]) if out and out[0] in ("split", "leaf") else -9

        with ThreadPoolExecutor(3) as pool:
            scores = list(pool.map(attempt, range(len(starts))))
        k = int(np.argmax(scores))
        if scores[k] < -1:
            raise RuntimeError(f"no usable starting parameters for map {self.i}")
        shutil.copy(next((self.dir / f"start{k}").glob("*0.raw")), self.dir / f"{self.root}.raw")
        for n in range(len(starts)):
            shutil.rmtree(self.dir / f"start{n}")
        (self.dir / "ready").touch()
        print(f"map {self.i}: bound on the whole domain U{scores[k]:+.4f}", flush=True)

    def nodes(self):
        """Preorder list of (name, words of the node file, or None for an open region)"""
        stack = [self.root]
        while stack:
            name = stack.pop()
            path = self.dir / f"{name}.node"
            tag = path.read_text().split() if path.exists() else None
            yield name, tag
            if tag and tag[0] == "S":
                stack += [name + "1", name + "0"]

    def progress(self):
        tags = list(self.nodes())
        return [n for n, t in tags if t is None], sum(t is not None and t[0] == "L" for _, t in tags)

    def row(self, name, score):
        v = np.fromfile(self.dir / f"{name}.raw")
        beta = v[-14:]
        total = beta.sum()
        weights = np.rint(1e6 * beta / total) if total > 1e-5 else 10**6 * np.eye(14)[0]
        tolerance = min(190, max(2, int((score - 0.0001) * 21000)))  # millionths
        head = [max(1, round(1e5 * total)), tolerance]
        return np.concatenate((head, weights, np.rint(v[:-14] * SCALE))).astype("<i4")

    def pack(self):
        lines = [str(self.i)] + [" ".join(r) for r in self.references]
        rows = []
        for name, tag in self.nodes():
            lines.append("L" if tag[0] == "L" else " ".join(tag))
            if tag[0] == "L":
                rows.append(self.row(name, float(tag[1])))
        return lzma.compress("\n".join(lines).encode() + b"\n\n" + encode(rows), preset=6)

    def finish(self, jobs):
        """Write the certificate and let the integer verifier decide. Rejected regions are fitted again with a higher goal, which can
        split them. Returns a message."""
        out = self.dir.parent / f"local{self.i}.xz"
        proposal = out.with_name(f"proposal{self.i}.xz")
        slack = 600 * Q("5.1e-10")
        known = {}  # results by name and node file, so that a repair does not repeat the other regions
        with TemporaryDirectory() as d:
            exe = Path(d) / "price"
            source = ROOT / "lens/price.cpp"
            subprocess.run(["g++", "-std=c++20", "-O3", "-march=native", str(source), "-o", str(exe)], check=True)
            for _ in range(4):
                proposal.write_bytes(self.pack())
                cases, limits = union.load(proposal, {self.i})
                state = {k: (k, (self.dir / f"{k}.node").read_text()) for k in cases}
                new = {k: v for k, v in cases.items() if state[k] not in known}
                with contextlib.redirect_stdout(io.StringIO()):
                    result = union.replay(new, exe, jobs)
                known.update({state[k]: m for k, (_, m) in result.items()})
                excess = {k: (union.U - Q(known[state[k]], 2**42)) * Q(10**5, cases[k][1]) + slack - limits[k] for k in cases}
                bad = [k for k in cases if excess[k] > 0]
                if not bad:
                    proposal.rename(out)
                    return f"map {self.i}: all {len(cases)} regions verified, {out.stat().st_size} bytes"
                print(f"map {self.i}: {len(bad)} of {len(cases)} regions rejected, fitting them again", flush=True)
                for k in bad:
                    (self.dir / f"{k}.node").unlink()
                with ThreadPoolExecutor(jobs) as pool:
                    while todo := self.progress()[0]:
                        logs = list(pool.map(lambda k: self.walk(k, self.dir, 600, REPAIR), todo))
                        if any("stuck" in text or "end" not in text for text in logs):
                            return f"map {self.i}: no progress on {todo[:4]}"
        return f"map {self.i}: {len(bad)} regions still rejected, for example {bad[:4]}"


def set_limits(wide):
    """Cutoffs of the balls. A work directory keeps those of its first start in references.txt."""
    if wide:
        from wide.entry import enlarge

        enlarge(union)


def build(work):
    exe = work / "walk"
    if not exe.exists():
        flags = ["-std=c++20", "-O3", "-march=native", "-mprefer-vector-width=512", "-ffast-math", "-fopenmp-simd"]
        subprocess.run(["g++", *flags, str(HERE / "walk.cpp"), "-o", str(exe), "-lmvec", "-pthread"], check=True)
    return exe


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("work", type=Path, help="work directory, created if necessary")
    p.add_argument("maps", type=int, nargs="+")
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--hours", type=float, default=24)
    p.add_argument("--wide", action="store_true", help="use the larger balls of wide/entry.py")
    a = p.parse_args()
    set_limits(a.wide)
    a.work.mkdir(parents=True, exist_ok=True)
    work = a.work.resolve()
    exe = build(work)
    maps = [Map(i, work, exe) for i in a.maps]
    for m in maps:
        m.prepare()
    end = time.time() + 3600 * a.hours
    running = {}  # future: (map, region)
    failed = set()
    finished = []
    shown = 0
    with ThreadPoolExecutor(a.jobs) as pool:
        while time.time() < end or running:
            for m in maps:
                if m in finished or time.time() >= end:
                    continue
                todo, closed = m.progress()
                active = [name for n, name in running.values() if n is m]
                if not todo:
                    finished.append(m)
                    continue
                for name in todo:
                    # a walker works on all parts of its region
                    if len(running) < a.jobs and name not in failed and not any(name.startswith(q) for q in active):
                        running[pool.submit(m.walk, name, m.dir, CHUNK)] = m, name
            if time.time() > shown + 60:
                shown = time.time()
                status = [(m.i, *m.progress()) for m in maps if m not in finished]
                print("  ".join(f"{i}: {closed} closed, {len(todo)} open" for i, todo, closed in status), flush=True)
            if not running:
                break
            for f in wait(running, timeout=10, return_when=FIRST_COMPLETED)[0]:
                m, name = running.pop(f)
                lines = f.result().splitlines()
                stuck = [line.split()[1] for line in lines if line.startswith("stuck")]
                if not lines or not lines[-1].startswith("end"):
                    stuck.append(name)
                failed.update(stuck)
                for q in stuck:
                    print("no further cut or early end at", q, flush=True)
    for m in finished:
        if not (work / f"local{m.i}.xz").exists():
            print(m.finish(a.jobs), flush=True)
    print("unfinished maps", [m.i for m in maps if m not in finished])


if __name__ == "__main__":
    main()
