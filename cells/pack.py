"""Pack numerical proposals, leaving decisions to the integer verifier."""

from pathlib import Path
import numpy as np
import sys


def leaf(path, eps):
    y = np.fromfile(path, "<f8")
    if len(y) != 5570 or not np.isfinite(y).all():
        raise ValueError(path)
    return f"L {eps}\n".encode() + np.rint(y * 2**22).astype("<i4").tobytes()


def tree(folder, scale=1.0):
    lines = iter((folder / "shape").read_text().splitlines())

    def sub(prefix):
        s = next(lines).split()
        if s[0] == "L" and (not prefix or s[2] == prefix):
            return leaf(folder / (prefix or "root"), max(1, int(scale * int(s[1]))))
        if s[0] == "S":
            return (" ".join(s) + "\n").encode() + sub(prefix + "0") + sub(prefix + "1")
        raise ValueError((s, prefix))

    x = sub("")
    if next(lines, None) is not None:
        raise ValueError(folder)
    return x


def combine(rows):
    return f"{len(rows)}\n".encode() + b"".join(
        f"{i}\n".encode() + data for i, data in rows
    )


if __name__ == "__main__":
    root = Path(sys.argv[1])
    i = int(sys.argv[2])
    path = root / ("br%d" % i)
    data = tree(path, float(sys.argv[3]) if len(sys.argv) > 3 else 1)
    (root / ("try%d" % i)).write_bytes(combine([(i, data)]))
