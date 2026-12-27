"""Reflections and order-three rotations for the larger annulus.

Call gram.windows(610) first. See README.md for the errors and the rotation argument.
"""

import sys
from functools import lru_cache
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from softplus.domain import A, Mat, base, centers, dot, eye, norm, numeric, permutations, positive, require, rotation
from wide import chart
from wide.check import up

C3 = "C3"
SIGNS = {0: (-1,-1,-1,1,-1,1,1), 1: (-1,-1,1,-1,1,-1,-1),
         429: (-1,-1,1,1,-1,1,1), 6066: C3}


def _map(proposal):
    """Orthogonal order-three proposal. Each coordinate belongs to just one block."""
    n = len(proposal)
    result = eye(n)
    unused = set(range(n))
    while unused:
        i = min(unused)
        unused.remove(i)
        if proposal[i,i] > 0:
            continue
        j = max(unused, key=lambda a: abs(proposal[a,i]))
        unused.remove(j)
        s = 1 if proposal[j,i] > 0 else -1
        result[i,i] = result[j,j] = -A(1)/2
        result[j,i] = s * A(3).sqrt()/2
        result[i,j] = -result[j,i]
    return result


def _weak(direction):
    result = eye(7)
    for i, s in ((0,1),(2,-1),(5,1)):
        j = i + 1
        result[i,i] = result[j,j] = -A(1)/2
        result[j,i] = direction*s*A(3).sqrt()/2
        result[i,j] = -result[j,i]
    return result


def _compare_aliases(label, rows):
    """The order-three orbit can be incomplete in aliases.txt. Bound every used normalizer directly."""
    K = chart.window(label)
    P, T = centers.read(label)[:2]
    V = base(label)[0].transpose()
    aliases = chart.aliases(label)
    require(len(aliases) == len(rows))
    for (k, perm), row in zip(aliases, rows):
        ref = centers.read(k)[0]
        Y = Mat([ref[ord(c) - 97] for c in perm])
        Y = (Y * rotation(Y, Mat(P))).tolist()
        u = []
        for i, y in enumerate(Y):
            den = 1 + dot(P[i], y)
            require(den > 0)
            u.extend([2 * dot(T[2*i+j], y) / den for j in range(2)])
        z = (V * Mat([[v] for v in u])).entries()
        m = max(norm(u[2*i:2*i+2]) for i in range(25))
        h = norm(z[7:])
        require(h > A(".01") and m < 2)
        cost = dot(u, u) + K*K*m*m/(4-m*K)
        ratio = chart.kappa2(k) / chart.kappa2(label)
        cost += (1-ratio) * (chart.kappa2(label) if chart.EDGES[k][-1] <= chart.EDGES[label][-1]
                             else chart.old_radius(label)**2)
        line = [v/h for v in z] + [cost/(2*h)]
        require(norm([x-y for x,y in zip(line,row)]) < A("1e-9"))


@lru_cache(maxsize=12)
def _certify(label, edges):
    P, T = centers.read(label)[:2]
    V = base(label)[0]
    M = Mat(P)
    positive(eye(3) * A("8.4") - M.transpose() * M)
    positive(V.transpose() * V - eye(47) * A("1.000003"))
    B = Mat([[sum(V[2*i+k, j] * T[2*i+k][a] for k in range(2))
              for j in range(47)] for i in range(25) for a in range(3)])
    rows = [a + n + [b] for a, n, b in chart.lines(label)]
    require(all(norm(row[:-1]) < 10 for row in rows))
    proposed = numeric(Mat(rows))
    perms = permutations(label)[1:]
    require(len(perms) == (2 if label == 6066 else 1))
    seen = set()
    for perm in perms:
        require(sorted(perm) == list(range(25)))
        N = Mat([P[i] for i in perm])
        Q = rotation(N, M)
        require(norm((N*Q-M).entries()) < A("6e-12"))
        columns = []
        for j in range(47):
            Y = Mat([[B[3*i+a,j] for a in range(3)] for i in perm])
            columns.append((Y * Q).entries())
        C = Mat(columns).transpose()
        proposal = numeric(B.transpose() * C)
        if label == 6066:
            D = _map(proposal)
            direction = 1 if proposal[1,0] > 0 else -1
            seen.add(direction)
            require(norm([D[i,j] for i in range(7) for j in range(7,47)]) < A("1e-20"))
            weak = _weak(direction)
            require(norm([D[i,j]-weak[i,j] for i in range(7) for j in range(7)]) < A("1e-20"))
        else:
            signs = [1 if proposal[i,i] > 0 else -1 for i in range(47)]
            require(tuple(signs[:7]) == SIGNS[label])
            D = Mat(np.diag(signs).tolist())
            for row in rows:
                signed = [x*d for x,d in zip(row,signs+[1])]
                i = np.linalg.norm(proposed - np.array(signed,float),axis=1).argmin()
                require(norm([x-y for x,y in zip(signed,rows[i])]) < A("1e-9"))
        require(norm((C-B*D).entries()) < A("5e-9"), f"frame {label}: {norm((C-B*D).entries())}")
    if label == 6066:
        require(seen == {-1,1})
        _compare_aliases(label, rows)
    return SIGNS[label]


def certify(label, high=None):
    """Return seven signs or C3. Pass the result to reflected()."""
    require(label in SIGNS)
    K = chart.window(label)
    require(K >= A(".48") and K < A(".6101"))
    if high is not None:
        require(abs(K - A(high)) < A("1e-14"))
    return _certify(label,tuple(chart.EDGES[l] for l in chart.LABELS))


def folded_lines(label):
    certify(label)
    loss = A("1.2e-7" if label == 6066 else "2e-9")
    return [(a,n,b+loss) for a,n,b in chart.lines(label)]


def check_weights(mu, multipliers):
    require(0 <= mu <= 2 and sum(A(float(v)) for _,v in multipliers) < 20)


@lru_cache(maxsize=2000)
def _monomial(k, direction):
    D = _weak(direction).tolist()
    terms = {(): A(1)}
    for i in k:
        result = {}
        for j,x in enumerate(D[i]):
            if x.is_zero():
                continue
            for key, coeff in terms.items():
                target = tuple(sorted(key+(j,)))
                result[target] = result.get(target,A(0)) + x*coeff
        terms = result
    return terms


def _rotate(p, direction):
    exact = {}
    for k,v in p.items():
        for key,x in _monomial(k,direction).items():
            exact[key] = exact.get(key,A(0)) + A(float(v))*x
    result = {k:float(x.mid()) for k,x in exact.items()}
    cost = sum((x-A(result[k])).abs_upper() for k,x in exact.items())
    result[()] = float(np.nextafter(result[()] - up(cost), -np.inf))
    return result


def reflected(polynomials, signs, fold=True, high=None):
    """Return the two or three orbit copies in separate blocks."""
    require(signs in SIGNS.values())
    label = next(l for l in SIGNS if SIGNS[l] == signs)
    R = chart.window(label)
    if high is not None:
        R = A(high)
    require(R >= A(".47") and R < A(".611"))
    original, mirror, other = [], [], []
    for p in polynomials:
        lip = sum(A(float(abs(v)))*len(k) for k,v in p.items())
        loss = up(A("1.4e-6") + A("4e-9")/R * lip)
        q = p.copy()
        q[()] = float(np.nextafter(q[()] - loss,-np.inf))
        original.append(q if fold else p)
        if signs == C3:
            mirror.append(_rotate(q,1))
            other.append(_rotate(q,-1))
        else:
            mirror.append({k:(-v if sum(signs[i]<0 for i in k)%2 else v) for k,v in q.items()})
    return original + mirror + other


if __name__ == "__main__":
    from bridge.enlarge.gram import windows
    windows(610)
    for label in chart.LABELS:
        signs = certify(label)
        print(label, signs, len(reflected([{():1., (1,3): .1}], signs)), flush=True)
