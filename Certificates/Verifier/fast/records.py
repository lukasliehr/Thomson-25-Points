"""Little-endian witness records. All identifiers are local to the specified word list."""

import lzma
import struct
from pathlib import Path

N_WORD = 162
HEADER = struct.Struct("<ii")
HERE = Path(__file__).resolve().parent


def require(test):
    if not test:
        raise ArithmeticError("invalid graph witness list")


def load_words(path):
    words = {}
    for l in Path(path).read_text().splitlines():
        i, w = l.split()
        i = int(i)
        require(i not in words and len(w) == N_WORD)
        words[i] = w
    return words


def size(wide):
    return HEADER.size + N_WORD + 4 * ((13 * 16 if wide else 7 * 8) * 25 + 25 + 5 * 69)


def pack(i, word, data, wide):
    ans = HEADER.pack(i, N_WORD) + word.encode("ascii") + data
    require(len(ans) == size(wide))
    return ans


def records(blob, wide):
    k = size(wide)
    require(len(blob) % k == 0)
    seen = set()
    for j in range(0, len(blob), k):
        i, n = HEADER.unpack_from(blob, j)
        require(n == N_WORD and i not in seen)
        seen.add(i)
        yield (
            i,
            blob[j + HEADER.size : j + HEADER.size + n].decode("ascii"),
            blob[j : j + k],
        )


def save(path, data):
    Path(path).write_bytes(lzma.compress(data, preset=5))


def read(path):
    return lzma.decompress(Path(path).read_bytes())
