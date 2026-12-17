"""Use the degree-one square left over in a projection certificate."""

from functools import lru_cache
from itertools import combinations
import lzma
import numpy as np
from lens.check import A, Mat, Q, HERE, eye, require
from kernel import positive, numeric, midmat

PAIRS = list(combinations(range(25), 2))


def certificates():
    out = {}
    for line in (
        lzma.decompress((HERE / "gram.xz").read_bytes()).decode("ascii").splitlines()
    ):
        key, *data = line.split()
        require(
            key not in out and len(data) >= 25 and len(data) % 2 == 1,
            "Gram certificate",
        )
        out[key] = list(map(int, data))
    return out


@lru_cache(maxsize=19)
def intervals(word):
    graph = [{ord(c) - 97 for c in row} for row in word.split(",")]
    floors = (0, 0, 925, 1200, 1500, 1750)
    ranges = []
    index = 0
    for i, j in PAIRS:
        if j in graph[i]:
            ranges.append(index)
            index += 1
        else:
            seen = {i}
            for h in range(1, 6):
                seen = seen.union(*(graph[t] for t in seen))
                if j in seen:
                    break
            ranges.append((floors[h], 2000))
    require(index == 69, "edge order")
    return ranges


def lower(word, box, H, row, coeff):
    # The first 25 by 24 factor is Y_1, at scale 2^26.
    Y = Mat([[int(v) for v in r] for r in row[16:616].reshape(25, 24)])
    b = int(row[0])
    require(b > 0, "positive price")
    C = eye(25) - H + (Y * Y.transpose()) * (A(50000) / (b * 2**52))
    d = 10**8
    for i in range(25):
        C[i, i] -= A(coeff[i]) / d
    value = Q(sum(coeff[:25]), d)
    spans = intervals(word)
    for k, j in zip(coeff[25::2], coeff[26::2]):
        require(0 <= k < 300, "pair index")
        u, v = PAIRS[k]
        bound = spans[k]
        l, h = box[bound] if isinstance(bound, int) else bound
        r = l if j >= 0 else h
        value -= Q(j, d) * (1 - Q(r * r, 2000000))
        C[u, v] += A(j) / (2 * d)
        C[v, u] += A(j) / (2 * d)
    # A numerical negative part proposes a factor. Only the exact matrix
    # identity and the two outward inequalities matter.
    vals, V = np.linalg.eigh(numeric(C))
    F = midmat(V * np.sqrt(np.maximum(0.0, 2.0e-8 - vals)))
    W = F * F.transpose()
    positive((C + W) * A(65536))
    return A(value.numerator) / value.denominator - A("8.536") * sum(
        W[i, i] for i in range(25)
    )
