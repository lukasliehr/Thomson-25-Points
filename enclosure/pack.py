"""Generate fixed-grid proposals for the previous 1,038 residual maps."""

from pathlib import Path
import sys
import os

os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / "fast"))
from records import pack, load_words, require
from pack import reduce


def assemble(directory, omit):
    allrows = {}
    for branch in ["high", "mixed"]:
        part = load_words(root / f"run/{branch}_left.txt")
        require(not part.keys() & allrows.keys())
        allrows.update(part)
    out = bytearray()
    for i, word in sorted(allrows.items()):
        if i in omit:
            continue
        x = np.fromfile(directory / str(i), dtype="<f8")
        require(len(x) == 5570)
        out += pack(i, word, reduce(x, 16).tobytes(), True)
    return bytes(out)


if __name__ == "__main__":
    src, dest = sys.argv[1:3]
    Path(dest).write_bytes(assemble(Path(src), set()))
