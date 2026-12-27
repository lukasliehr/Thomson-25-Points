"""Generate and independently check a short degree-13 pass from degree-7 seeds.
Pass precomputed table directory and fit directory. Reverification always
regenerates the numerical tables separately via fast/verify.py.
"""

from pathlib import Path
import sys, os, subprocess, concurrent.futures

for var in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[var] = "1"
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
    prog = root / "trial"
    flags = (
        ["-DRANK=16", "-DEXTRA_PASS"]
        if (seed / str(next(iter(words)))).stat().st_size == 44560
        else ["-DRANK=8"]
    )
    subprocess.run(
        [
            "g++",
            "-std=c++17",
            "-Ofast",
            *flags,
            "-march=native",
            "-mprefer-vector-width=512",
            "-I" + str(Path(__file__).resolve().parents[1] / "fast"),
            str(Path(__file__).with_name("quick.cpp")),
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
            lst = root / f"part{k}"
            lst.write_text("".join(f"{i} {words[i]}\n" for i in todo))
            with open(root / f"part{k}.log", "w") as f:
                subprocess.run(
                    [
                        prog,
                        lst,
                        str(len(todo)),
                        ".4",
                        str(nsteps),
                        "1",
                        str(root) + "/",
                        str(seed.resolve()) + "/",
                    ],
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

    with concurrent.futures.ThreadPoolExecutor(njobs) as pool:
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
