"""Recheck promising complete cells from a numerical refinement using directed intervals."""

import sys, os, subprocess, lzma, resource
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

os.environ["OPENBLAS_NUM_THREADS"] = "1"
from pack import leaf, combine

HERE = Path(__file__).resolve().parent


def run(words, folder, dest, workers, threshold):
    dest.mkdir(parents=True, exist_ok=True)
    exe = dest / "replay"
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    subprocess.run(
        [
            "g++",
            "-std=c++20",
            "-O3",
            "-march=native",
            str(HERE / "replay.cpp"),
            "-o",
            exe,
        ],
        check=True,
    )
    scores = {}
    for path in folder.glob("part*.log"):
        for line in path.read_text().splitlines():
            if "ms" in line:
                j, _, m, *_ = line.split()
                if float(m) > threshold:
                    scores[int(j)] = float(m)
    subset = {int(r.split()[0]) for r in Path(words).read_text().splitlines()}

    def evaluate(j):
        if j not in subset:
            return None
        dst = dest / (str(j) + ".bin")
        eps = max(2, int((scores[j] - 0.0009) * 12500))
        payload = leaf(folder / str(j), eps)
        dst.write_bytes(combine([(j, payload)]))
        result = subprocess.run([exe, words, dst], text=True, capture_output=True)
        print(j, eps, result.returncode, result.stdout.strip(), flush=True)
        if result.returncode == 0:
            return j, payload
        return None

    with ThreadPoolExecutor(workers) as pool:
        out = [
            x for x in pool.map(evaluate, sorted(scores, key=lambda a: -scores[a])) if x
        ]
    if out:
        (dest / "extra.xz").write_bytes(lzma.compress(combine(out)))
        print("extra adaptive exclusions", len(out), flush=True)


if __name__ == "__main__":
    source, directory, dest, workers, tol = sys.argv[1:]
    run(Path(source), Path(directory), Path(dest), int(workers), float(tol))
