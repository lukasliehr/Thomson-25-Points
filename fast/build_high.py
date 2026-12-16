"""Optional extraction of compact certificates from a directory of 3008 fitted medium vectors."""

import os
import subprocess
import sys
import tempfile
from pathlib import Path

os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np

from records import pack, require, save
from reduce import high, prior
from verify import compile_cpp, tables


def compact(raw):
    x = np.frombuffer(raw, "<i4").astype(float)
    y = x[: 7 * 25 * 8].reshape(7, 25, 8)
    u, s, _ = np.linalg.svd(y, full_matrices=False)
    y[:] = u * s[:, None, :]
    y[:, :, 1:] = np.rint(y[:, :, 1:] / 32) * 32
    y[:] = np.where((s < 60)[:, None, :], 0, y)
    return (np.rint(x / 4) * 4).astype("<i4").tobytes()


def build(source, seeds, directory, where):
    words = high(source)
    save(directory / "high.out.xz", source.read_bytes())
    transfer, matched = prior(words)
    exe = where / "check"
    compile_cpp("check.cpp", exe, False)
    tab = tables(where, False)

    def screen(rows):
        f = where / "rows.bin"
        f.write_bytes(b"".join(rows.values()))
        r = subprocess.run([exe, tab, f], capture_output=True, text=True)
        print(r.stderr, flush=True)
        output = [s.split() for s in r.stdout.splitlines()]
        require(r.returncode in (0, 1) and list(rows) == [int(r[0]) for r in output])
        return {int(i): (int(b), int(win)) for i, b, win, margin in output}

    raw = {i: (seeds / str(i)).read_bytes() for i in words}
    rows = {i: pack(i, w, raw[i], False) for i, w in words.items()}
    status = screen(rows)
    wins = {i for i in words if status[i][1]}
    add = {
        i: pack(i, w, compact(raw[i]), False)
        for i, w in words.items()
        if i in wins - (transfer | matched)
    }
    comp = screen(add)
    for i in add:
        if not comp[i][1]:
            add[i] = rows[i]
    save(directory / "medium.xz", b"".join(add.values()))
    unresolved = "".join(
        f"{i} {w}\n" for i, w in words.items() if i not in (transfer | matched | wins)
    )
    (directory / "residual.txt").write_text(unresolved)
    (directory / "high.csv").write_text(
        "index,medium_numerator,medium_success,transfer,matched,additional\n"
        + "".join(
            f"{i},{b},{ok},{int(i in transfer)},{int(i in matched)},{int(i in add)}\n"
            for i, (b, ok) in status.items()
        )
    )
    print(
        "raw wins",
        len(wins),
        "incremental",
        len(add),
        "remaining",
        len(unresolved.splitlines()),
    )


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        build(Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]), Path(tmp))
