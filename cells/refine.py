"""Refine inconclusive matrices and check the improved integer bounds."""

from pathlib import Path
import sys, os, subprocess
from concurrent.futures import ThreadPoolExecutor

for v in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "RAYON_NUM_THREADS"):
    os.environ[v] = "1"
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "fast"))
from records import require, load_words, save, pack
from pack import reduce
import numpy as np


def go(src, dest, cache, njobs, nsteps, seed):
    root = dest.resolve()
    root.mkdir(exist_ok=True, parents=True)
    words = load_words(src)
    if not words:
        print("Empty batch")
        return
    prog = root / "refine"
    subprocess.run(
        [
            "g++",
            "-std=c++20",
            "-Ofast",
            "-DRANK=16",
            "-march=native",
            "-mprefer-vector-width=512",
            str(Path(__file__).with_name("polish.cpp")),
            "-o",
            prog,
        ],
        check=True,
    )

    def fit(k):
        ids = list(words)[k::njobs]
        todo = [
            i
            for i in ids
            if not (root / str(i)).exists() or (root / str(i)).stat().st_size != 44560
        ]
        if todo:
            with open(root / f"part{k}.log", "w") as f:
                subprocess.run(
                    [prog, seed, root, str(nsteps), src],
                    input="".join(f"{i} 0\n" for i in todo),
                    text=True,
                    stdout=f,
                    check=True,
                )
        if not ids:
            return []
        binary = root / f"trial{k}.bin"
        with open(binary, "wb") as f:
            for i in ids:
                v = np.fromfile(root / str(i), dtype="<f8")
                require(len(v) == 5570)
                f.write(pack(i, words[i], reduce(v, 16).tobytes(), True))
        trial = subprocess.run(
            [cache / "check-wide", cache / "wide.bin", binary],
            capture_output=True,
            text=True,
        )
        require(trial.returncode in (0, 1))
        lines = [l.split() for l in trial.stdout.splitlines()]
        require([int(v[0]) for v in lines] == ids)
        print(k, trial.stderr, flush=True)
        return lines

    with ThreadPoolExecutor(njobs) as pool:
        result = sum(pool.map(fit, range(njobs)), [])
    winners = {int(i) for i, t, b, z in result if b == "1"}
    blob = bytearray()
    for i, w in words.items():
        if i in winners:
            blob += pack(
                i,
                w,
                reduce(np.fromfile(root / str(i), dtype="<f8"), 16).tobytes(),
                True,
            )
    if blob:
        save(root / "wide.xz", blob)
    (root / "remaining.txt").write_text(
        "".join(f"{i} {w}\n" for i, w in words.items() if i not in winners)
    )
    print(len(words), len(winners), len(words) - len(winners), flush=True)


if __name__ == "__main__":
    source, dest, cache, jobs, steps, seed = sys.argv[1:]
    go(Path(source), Path(dest), Path(cache), int(jobs), int(steps), Path(seed))
