"""Fit matrix witnesses on cyclic words, then independently verify the winning rows."""

import os

for name in ["OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"]:
    os.environ[name] = "1"
import argparse
import concurrent.futures
import subprocess
from pathlib import Path

import numpy as np

from pack import reduce
from records import load_words, pack, require, save
from verify import compile_cpp, tables


def screen(words, directory, source, args, wide):
    prefix = "wide" if wide else "medium"
    exe = directory / ("fit-" + prefix)
    checkout = directory / ("check-" + prefix)
    out = directory / ("fits-" + prefix)
    out.mkdir(exist_ok=True)
    data = tables(directory, wide)
    compile_cpp("check.cpp", checkout, wide)
    uses_seed = wide or args.seeds is not None
    if not uses_seed:
        compile_cpp(
            "medium.cpp",
            exe,
            False,
            ("-Ofast", "-mprefer-vector-width=512") if args.vector else ("-Ofast",),
        )
    if wide:
        opts = ["-Ofast", "-DRANK=16"]
        if args.vector:
            opts.append("-mprefer-vector-width=512")
        compile_cpp("exp.cpp", exe, False, opts)
    seed = args.seeds.resolve() if args.seeds is not None else directory / "fits-medium"
    jobs = min(args.jobs, len(words))

    def part(i):
        portion = list(words)[i::jobs]
        nbytes = (
            8 * (13 * 25 * 16 + 25 + 5 * 69) if wide else 4 * (7 * 25 * 8 + 25 + 5 * 69)
        )
        if not args.refit:
            portion = [
                j
                for j in portion
                if not (
                    (out / str(j)).is_file() and (out / str(j)).stat().st_size == nbytes
                )
            ]
        if not portion:
            return
        g = directory / f"{prefix}.{i}.txt"
        g.write_text("".join(f"{j} {words[j]}\n" for j in portion))
        steps = args.wide_steps if wide else args.steps
        command = [
            exe,
            g,
            str(len(portion)),
            ".4" if wide else ".55",
            str(steps),
            "1" if wide else "0",
            str(out) + "/",
        ]
        if wide:
            command.append(str(seed) + "/")
        with open(directory / f"{prefix}.{i}.log", "w") as log:
            subprocess.run(command, stdout=log, check=True, cwd=directory)

    if not uses_seed or wide:
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
            list(pool.map(part, range(jobs)))
    else:
        out = seed
    blob = directory / (prefix + ".witnesses.bin")
    offsets = {}
    with open(blob, "wb") as f:
        for i, w in words.items():
            raw = (out / str(i)).read_bytes()
            if wide:
                raw = reduce(np.frombuffer(raw, dtype="<f8"), 16).tobytes()
            item = pack(i, w, raw, wide)
            offsets[i] = f.tell(), len(item)
            f.write(item)
    res = subprocess.run(
        [checkout, data, blob], capture_output=True, text=True, cwd=directory
    )
    print(res.stderr, end="", flush=True)
    require(res.returncode in [0, 1])
    rows = [line.split() for line in res.stdout.splitlines()]
    require(len(rows) == len(words) and [int(r[0]) for r in rows] == list(words))
    accepted = {int(i) for i, b, ok, m in rows if ok == "1"}
    records = bytearray()
    with open(blob, "rb") as f:
        for i in words:
            if i in accepted:
                pos, n = offsets[i]
                f.seek(pos)
                records += f.read(n)
    if records:
        save(directory / (prefix + ".xz"), records)
    (directory / (prefix + ".csv")).write_text(
        "index,lower_bound_numerator,excluded,margin\n"
        + "".join(",".join(r) + "\n" for r in rows)
    )
    return {i: w for i, w in words.items() if i not in accepted}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "source",
        type=Path,
        help="plantri -a output or a file of ID, cyclic-word pairs separated by a space",
    )
    parser.add_argument("directory", type=Path)
    parser.add_argument(
        "--numbered",
        action="store_true",
        help="First column is a unique ID instead of the vertex count",
    )
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument(
        "--refit",
        action="store_true",
        help="Ignore existing fitted vectors in this output directory",
    )
    parser.add_argument("--steps", type=int, default=235)
    parser.add_argument(
        "--wide", action="store_true", help="Also run degree 13 on the medium survivors"
    )
    parser.add_argument("--wide-steps", type=int, default=370)
    parser.add_argument(
        "--seeds", type=Path, help="Use a previously populated fits-medium directory"
    )
    parser.add_argument(
        "--vector", action="store_true", help="Ask GCC on x86 to prefer 512-bit vectors"
    )
    args = parser.parse_args()
    require(args.jobs > 0 and args.steps > 0 and args.wide_steps > 0)
    root = args.directory.resolve()
    root.mkdir(exist_ok=True, parents=True)
    initial = root / "source.txt"
    if args.numbered:
        words = load_words(args.source)
    else:
        words = {}
        for i, line in enumerate(args.source.read_text().splitlines()):
            n, w = line.split()
            require(n == "25" and len(w) == 162)
            words[i] = w
    require(words)
    text = "".join(f"{i} {w}\n" for i, w in words.items())
    if initial.exists():
        require(initial.read_text() == text)
    initial.write_text(text)
    for wide in (False, True):
        if not words or (wide and not args.wide):
            break
        words = screen(words, root, initial, args, wide)
    (root / "unresolved.txt").write_text(
        "".join(f"{i} {w}\n" for i, w in words.items())
    )
    print(f"{len(words)} cases unresolved", flush=True)


if __name__ == "__main__":
    main()
