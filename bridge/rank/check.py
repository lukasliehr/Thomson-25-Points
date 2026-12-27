"""Directed verification of the displacement charts on the 13-map frontier.

Run after lens/union.py, the local and graph exclusions and metricplus.
No optimizer or stored floating-point witnesses are used.
"""
import argparse
from functools import lru_cache
import json
import lzma
from pathlib import Path
import sys

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from lens.union import HERE, Mat, A, U, Q, projector, words, decode, require
from kernel import eye, midmat, numeric, positive
from net.price import choices
from refined.geometry import read_cases

MU = A(25) / 3

# All radius bounds in thousandths. Each shape block contains six sorted
# semiaxis limits at indices 1, 5, 10, 20, 30 and 39, then a geometric mean.
ALL = {
    59: (807,672, 428,454,476,535,665,768,553, 471,490,523,596,688,790,600),
    60: (832,700, 447,471,497,561,694,795,575, 490,512,545,619,719,820,625),
    0: (981,788, 502,530,565,634,787,916,657, 566,593,625,699,826,961,715),
}
EIGHT = {
    59: (450,471,498,577,679,781,577),
    60: (465,491,519,594,699,814,599),
    0: (536,570,605,686,796,954,690),
}


def constants():
    """Scalar bounds for the differential, determinant and volume comparisons."""
    c, d = A('.66'), A('.99')
    require(1 - A('.82')**2/2 > c, 'radial component')
    f, g = A('1.65'), A('1.39')
    require(f*f > 2 + (1-c)*(1/c + 1/(4*c*c)), 'inertia differential')
    require(g*g > (1+c)/(2*c*c), 'centroid differential')
    boost = g*d/4
    stretch = A('.45')
    op = (boost**2 + (stretch*f*d)**2).sqrt() + stretch*A('.055')
    hs = (boost**2 + (stretch*d)**2*(f*f + A('.5'))).sqrt() + (
        A(2).sqrt()*stretch*A('.055'))
    m = A('.989')
    require(op < A('.84') and hs < A('.92'), 'differential')
    u, r = A('.85'), A('.92') / m
    require(A('.84') < m*u and -(1-u).log()-u < A('1.5')*u*u, 'log remainder')
    determinant = m**8 * (-A(8).sqrt()*r - A('1.5')*r*r).exp()
    require(determinant > A('.017'), 'Jacobian')
    scale = 2*41*43*47 / A.pi()
    for k, ambient, bound, retained, eight_bound in [
            (59,'.836','1e-13','3e-6','6e-7'),
            (60,'.836','5e-13','12e-6','2.5e-6'),
            (0,'.969','1e-13','8e-6','2e-6')]:
        R = A(ambient)
        p = A(ALL[k][8])/1000
        vol = scale*p**39*(A('.01645')/4)**3*(A('.225')*A('.274'))**5
        require(vol < A('.017')*R**47*A(bound), ('47-volume', k, vol))
        require((A(ALL[k][-1])/1000)**39 < R**39*A(retained), ('39-volume', k))
        require((A(EIGHT[k][-1])/1000)**39 < R**39*A(eight_bound), ('eight-volume', k))


def domains():
    """Match the first factors with the previously checked export."""
    ids = {int(x.split()[0]): x.split()[1] for x in
           (ROOT / 'closing/left.txt').read_text().splitlines()}
    require(len(ids) == 13 and ids.items() <= words().items(), 'map list')
    rows = {}
    with lzma.open(HERE / 'open.jsonl.xz') as f:
        for record in map(json.loads, f):
            if record['map'] in ids:
                key = record['leaf']
                require(key not in rows, 'duplicate')
                rows[key] = record
    require(len(rows) == 1962, 'frontier count')
    for fname, group in [('tighter.xz', {59, 60}), ('union.xz', set(words()) - {59, 60, 73})]:
        header, payloads = decode((HERE / fname).read_bytes(), 9842)
        for k in sorted(group):
            require(int(header.readline()) == k, 'map order')
            matches = [header.readline().split() for _ in range(14)]
            def visit(path):
                tag = header.readline().split()
                if tag[0] == 'S':
                    yield from visit(path + '0')
                    yield from visit(path + '1')
                else:
                    require(tag == ['L'], 'leaf')
                    r = next(payloads)
                    if k in ids:
                        record = rows.pop(path)
                        refs = [[int(a), p, int(w)] for (a, p), w in zip(matches, r[2:16]) if w]
                        require(record['matches'] == refs and record['b'] == r[0] > 0
                                and record['map'] == k, 'leaf records')
                        yield record, r[16:616].copy()
            yield from visit(f'{k}_')
        require(not header.read() and next(payloads, None) is None, 'table exhaustion')
    require(not rows, 'missing records')


@lru_cache(None)
def component(a, perm):
    H = projector(a)
    p = [ord(c) - 97 for c in perm]
    return Mat([[H[i][j] for j in p] for i in p])


def projection(record, raw):
    total = sum(w for _, _, w in record['matches'])
    H = sum((component(a, p) * A(w) for a, p, w in record['matches']), Mat(25, 25)) / total
    Y = Mat(raw.reshape((25, 24)).tolist()) / (1 << 26)
    C = eye(25) - H + (Y * Y.transpose()) * (A(50000) / record['b'])
    q = (U - Q(record['numerator'], 1 << 42)) * Q(100000, record['b']) + 600 * Q('5.1e-10')
    return C, A(q.numerator) / q.denominator


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def norm(X):
    return sum(t*t for t in X.entries()).abs_upper().sqrt()


def frame(C):
    """Propose three columns, then orthonormalize them in ball arithmetic."""
    axes = []
    for z in np.linalg.eigh(numeric(C))[1][:, :3].T:
        v = list(map(A, z.tolist()))
        for u in axes:
            d = dot(u, v)
            v = [t - d*x for t, x in zip(v, u)]
        n = dot(v, v).sqrt()
        require(n > A('.9'), 'frame')
        axes.append([t/n for t in v])
    return Mat(axes).transpose()


def polar(C, q):
    """Return B, the shape on residual label space and the squared radius."""
    V = frame(C)
    T = V.transpose()
    H = V*T
    J = eye(25) - H
    L = T*C*V
    alpha = max(sum(abs(L[i,j]) for j in range(3)).upper() for i in range(3))
    leakage = norm(J*C*V)
    require(leakage < A('1e-8'), 'cross term')
    budget = q - A('8.1399')*sum(L[i,i] for i in range(3)) + 50*leakage
    W = J*(C - eye(25)*alpha)*J + H
    low = A(int(100000 * np.linalg.eigvalsh(numeric(W))[0]) - 1)/100000
    require(low > A('.9'), 'frame gap')
    positive((W - eye(25)*low)*65536)
    M = W.inv() - H
    s = budget/low
    require(0 < s < A('.86'), 'spectral residual')
    root = ((A('.274') + A('.817')*s)**2 + s*s/3).sqrt() / (
        MU.sqrt() + (MU - A('.1934') - s).sqrt())
    B = V*MU.sqrt()
    n = [dot(v, v).sqrt() for v in B.tolist()]
    deviation = sum((x-1)**2 for x in n).abs_upper().sqrt()
    require(deviation < A('.055'), 'row normalization')
    d = (s + root*root).sqrt() + deviation
    row = max(((budget*M[i,i]).sqrt() + n[i]*root/MU.sqrt()
               + abs(n[i]-1)).upper() for i in range(25))
    # Rotation after omitting any four rows, using the polar factor
    # on the 21 retained rows. The traceless symmetric part is all we need.
    half_trace = MU.sqrt()*(MU - A('.1934') - s).sqrt() - (2 + deviation)
    require(half_trace > 2 + deviation, 'retained symmetric part')
    tangent = (2 + deviation)*(s + root*root).sqrt()/(2*half_trace)
    delta = root + (2*MU/3).sqrt()*tangent**2/2
    eta = 2*delta**2
    return B, n, M*budget, (M*budget + H/2)*(1+eta), d, row


def columns(B, n):
    """The 3 rotation fields and the 8 fields generating the short coordinates."""
    a = 1/A(2).sqrt()
    b = 1/A(6).sqrt()
    rot, F = [], []
    for (x,y,z), size in zip(B.tolist(), n):
        block = Mat([[0,z,-y],[-z,0,x],[y,-x,0]])
        rot.extend(block.tolist())
        row = Mat([[x], [y], [z]])
        P = eye(3) - row*row.transpose()/(size*size)
        Q = Mat([[a*y, a*z, 0, a*x, b*x],
                 [a*x, 0, a*z, -a*y, b*y],
                 [0, a*x, a*y, 0, -2*b*z]])
        fields = P*Mat([u+v for u,v in zip((eye(3)/4).tolist(), (Q*A('.45')).tolist())])
        F.extend(fields.tolist())
    R, F = Mat(rot), Mat(F)
    K = R.transpose()*R
    positive(K)
    W = F - R*(K.inv()*(R.transpose()*F))
    positive(W.transpose()*W - eye(8)*A('.989')**2)
    return Mat([u+v for u,v in zip(rot,F.tolist())])


def lift(M):
    """Label form acting on three columns, with triples consecutive."""
    return Mat([[x if i == j else 0 for x in row for j in range(3)]
                for row in M.tolist() for i in range(3)])


def axes(B, fields, cov, count, embedding=False):
    # Project out the radial directions and the first count tangent fields.
    n = B.nrows()
    rad = [[x if i == j else 0 for j in range(n)]
           for i, v in enumerate(B.tolist()) for x in v]
    L = Mat([u+v[:count] for u,v in zip(rad,fields.tolist())])
    A0 = lift(cov)
    Z = np.linalg.qr(numeric(L), mode='complete')[0][:, n+count:]
    Z = midmat(Z @ np.linalg.eigh(Z.T @ numeric(A0) @ Z)[1])
    T = L.transpose()
    Y = Z - L*((T*L).inv()*(T*Z))
    g = Y.transpose()*Y
    h = (Y.transpose()*A0)*Y
    r = []
    m = 2*n-count
    scales = Mat(m,m)
    for i in range(m):
        require(g[i,i] - sum(abs(g[i,j]) for j in range(m) if j != i)
                > A('.9999999'), 'basis rank')
        t = h[i,i] + sum(abs(h[i,j]) for j in range(m) if j != i)
        scales[i,i] = t.upper().sqrt()
        r.append((t/A('.9999999')).sqrt().upper())
    if embedding:
        return Y*g.inv()*scales, scales.inv()*Y.transpose()
    return sorted(r)


def report(radii):
    product = A(1)
    for r in radii:
        product *= r
    return [radii[i] for i in (0,4,9,19,29,38)] + [product**(A(1)/39)]


def round_up(x):
    a = int(float(x)*10**7) + 2
    require(A(a) > x*10**7, 'rounding')
    return a


@lru_cache(None)
def selections(k):
    maps, transforms = read_cases(False)
    p = transforms[k]
    require(sorted(p) == list(range(25)) and maps[k] == words()[k], 'frame')
    return [[i for i in range(25) if p[i] not in {b for a,b in choice}]
            for choice in choices(8)]


def restricted(B, fields, kept, K, embedding=False):
    require(len(K) == 21, 'retained labels')
    sub = Mat([[kept[i,j] for j in K] for i in K])
    C = Mat([[B[i,j] for j in range(3)] for i in K])
    R = Mat([[fields[3*i+a,j] for j in range(3)] for i in K for a in range(3)])
    return axes(C, R, sub, 3, embedding)


def eight(k, B, fields, kept):
    values = []
    for K in selections(k):
        values.append([round_up(v) for v in report(restricted(B, fields, kept, K))])
    return list(map(max, zip(*values)))


def verify(task, mode):
    record, raw = task
    k = record['map']
    B,n,cov,kept,d,row = polar(*projection(record, raw))
    fields = columns(B, n)
    require(d < A('.99') and row < A('.82'), 'radial bounds')
    if mode == 'eight':
        return k, eight(k, B, fields, kept)
    radii = axes(B, fields, cov, 11)
    retained = axes(B, fields, kept, 3)[8:]
    return k, [round_up(x) for x in [d, row, *report(radii), *report(retained)]]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mode', choices=['all', 'eight'], default='all')
    parser.add_argument('--sample', type=int, default=0, help='trial, check only the first n rows')
    args = parser.parse_args()
    require(sys.byteorder == 'little', 'machine')
    constants()
    tasks = list(domains())
    if args.sample:
        tasks = tasks[:args.sample]
    out = []
    for task in tasks:
        out.append(verify(task, args.mode))
        if len(out) % 100 == 0:
            print('Checked', len(out), task[0]['leaf'], flush=True)
    for k in sorted({k for k,_ in out}):
        rows = [v for i,v in out if i == k]
        maxima = list(map(max, zip(*rows)))
        print(k, len(rows), *maxima, flush=True)
        limits = ALL if args.mode == 'all' else EIGHT
        caps = limits.get(k, limits[0])
        require(len(caps) == len(maxima) and
                all(x < 10000*b for x,b in zip(maxima,caps)), ('profile',k))
    print('Sample only' if args.sample else 'All', len(out), 'rows in units of 1e-7')


if __name__ == '__main__':
    main()
