#!/usr/bin/env python3
"""Verify the N=25 local minimum. Python >= 3.9, standard library only."""
from itertools import combinations
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
S = 10**126
N = 25
D = 2*N
V = range(N)


def require(ok, why="check failed"):
    if not ok:
        raise ArithmeticError(why)


class I:
    """Closed interval [lo/S, hi/S]. Endpoints and all operations use integers."""
    __slots__ = "lo", "hi"

    def __init__(self, lo, hi=None):
        self.lo, self.hi = lo, lo if hi is None else hi
        require(self.lo <= self.hi)

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __add__(a, b):
        if isinstance(b, int):
            return I(a.lo + b*S, a.hi + b*S)
        return I(a.lo + b.lo, a.hi + b.hi)

    __radd__ = __add__

    def __sub__(a, b):
        return a + (-b)

    def __rsub__(a, b):
        return (-a) + b

    def __mul__(a, b):
        if isinstance(b, int):
            x, y = a.lo*b, a.hi*b
            return I(min(x, y), max(x, y))
        p = a.lo*b.lo, a.lo*b.hi, a.hi*b.lo, a.hi*b.hi
        return I(min(p)//S, -(-max(p)//S))

    __rmul__ = __mul__

    def inv(a):
        require(a.lo > 0, "nonpositive denominator")
        return I(S*S//a.hi, -(-S*S//a.lo))

    def sqrt(a):
        require(a.lo >= 0)
        return I(isqrt(a.lo*S), isqrt(a.hi*S)+1)

    def absmax(a):
        return max(-a.lo, a.hi)


def frac(x, y):
    require(y > 0)
    return I(S*x//y, -(-S*x//y))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def sub(a, b):
    return [x-y for x, y in zip(a, b)]


def cross(a, b):
    return [a[i-2]*b[i-1] - a[i-1]*b[i-2] for i in range(3)]


def read_center():
    lines = (HERE / 'center.txt').read_text().splitlines()
    m = 10**int(lines[0])
    uv = [tuple(map(int, row.split())) for row in lines[1:]]
    require(len(uv) == N and len(set(uv)) == N)
    p, t, mirror = [], [], []
    for a, b in uv:
        mirror.append(uv.index((a, -b)))
        h = m*m + a*a + b*b
        def row(*args):
            return [frac(x, h) for x in args]
        p.append(row(2*m*m-h, 2*a*m, 2*b*m))
        t.extend([row(-2*a*m, h-2*a*a, -2*a*b), row(-2*b*m, -2*a*b, h-2*b*b)])
    return p, t, mirror


def derivatives(p, t, minimum_milli=677):
    """E, g, and H+R R^T at chart coordinate 0."""
    R = [cross(p[i//2], t[i]) for i in range(D)]
    H = [[dot(a, b) for b in R] for a in R]
    g = [I(0)]*D
    E = I(0)
    for i, j in combinations(V, 2):
        c = dot(p[i], p[j])
        r = (2-2*c).sqrt()
        require(1000*r.lo > minimum_milli*S)
        w = r.inv()
        E += w
        w3 = w*w*w
        w5 = w3*w*w
        idx = [2*i, 2*i+1, 2*j, 2*j+1]
        l = {a: dot(t[a], p[j if a//2 == i else i]) for a in idx}
        for a in idx:
            g[a] += w3*l[a]
            H[a][a] -= w3*c
            for b in idx:
                H[a][b] += 3*w5*l[a]*l[b]
                if a//2 != b//2:
                    H[a][b] += w3*dot(t[a], t[b])
    return E, g, H


def positive(A):
    """Schur complements of a symmetric matrix. Only lower triangle is read."""
    B = [row[:] for row in A]
    n = len(B)
    for k in range(n):
        require(B[k][k].lo > 0, f"unproven pivot {k}")
        inv = B[k][k].inv()
        for i in range(k+1, n):
            f = B[i][k]*inv
            for j in range(k+1, i+1):
                B[i][j] -= f*B[j][k]


def hull(p, mirror):
    # The existence argument puts the unique aligned minimizer in this box.
    x = [[v + I(-S//10**50, S//10**50) for v in a] for a in p]
    require([i for i in V if i == mirror[i]] == [2, 8, 13, 15, 23])
    r = {(i, j): dot(sub(x[i], x[j]), sub(x[i], x[j])).sqrt()
         for i, j in combinations(V, 2)}
    require(10**12*min(a.lo for a in r.values()) > 677647941289*S)
    require(10**12*min(a.hi for a in r.values()) < 677647941290*S)
    u = [sum(a.inv() for ij, a in r.items() if i in ij) for i in V]
    for i, j in combinations(V, 2):
        if j != mirror[i]:
            require(u[i].hi < u[j].lo or u[j].hi < u[i].lo)
    require(dot(x[2], x[8]).absmax() < S//2)
    faces = [list(map(int, line.split())) for line in (HERE/'faces.txt').read_text().splitlines()]
    require(len(faces) == len(set(map(frozenset, faces))) == 45)
    require(sorted(map(len, faces)) == [3]*44+[4])
    require(mirror[0] == 22 and mirror[11] == 21)
    degree = [0]*N
    heights = []
    for face in faces:
        require(all(i in V for i in face) and len(set(face)) == len(face))
        if len(face) == 4:
            require(set(face) == {0, 11, 21, 22})
        for i in face:
            degree[i] += 1
        i, j, k = face[:3]
        normal = cross(sub(x[j], x[i]), sub(x[k], x[i]))
        if dot(normal, x[i]).hi < 0:
            normal = [-v for v in normal]
        heights.append(dot(normal, x[i])*dot(normal, normal).sqrt().inv())
        for l in V:
            if l not in face:
                require(1000*dot(normal, sub(x[i], x[l])).lo > 47*S)
    h = I(min(a.lo for a in heights), min(a.hi for a in heights))
    c = (2-2*h).sqrt()
    require(519635713517*S < 10**12*c.lo and 10**12*c.hi < 519635713518*S)
    require(sorted(degree) == [5]*14 + [6]*11)
    print("Cs symmetry, 44 triangular facets and 1 quadrilateral. Degrees", *degree)
    print("Separation in (0.677647941289, 0.677647941290)")
    print("Covering chord in (0.519635713517, 0.519635713518)")


def main():
    p, t, mirror = read_center()
    energy, g, H = derivatives(p, t)
    require(sum(v.absmax()**2 for v in g)*10**114 < S*S)
    for i in range(D):
        H[i][i] -= frac(88, 10000)
    positive(H)
    print("Tangent gradient norm < 10^-57. Horizontal Hessian > 0.0088 I at center.")
    print("Local result applies within aligned chordal L2 distance 10^-6.")
    # Account for the energy decrease from the center to the actual solution.
    lower = 24381276029876573686843843553107353839662123862890472612656643511514683677063252552
    den = 10**(len(str(lower))-3)
    require(lower*S < den*(energy.lo-S//10**110) and den*energy.hi < (lower+1)*S)
    print("Energy, truncated after", len(str(den))-1, "decimal places")
    print(f"{lower//den}.{lower%den}")
    hull(p, mirror)


if __name__ == "__main__":
    main()
