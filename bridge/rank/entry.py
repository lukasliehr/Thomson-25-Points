"""Simultaneous inner boxes for every retained chart on each leaf."""

from pathlib import Path
import sys
import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from bridge.rank.check import (A, MU, Mat, columns, domains, eye, norm, positive,
                               polar, projection, read_cases, require, selections, lift,
                               dot, midmat, numeric)
from bridge.rank.box import orthogonal, vector, tangent
from net.boxes import reference, NATIVE


def speed(k):
    return A('.830' if k in (59,60) else '.970')


def direct(B,n,shape,labels,refs,p):
    counts = []
    shift = A('.0002')*A(39).sqrt()
    rot = columns(B,n)
    for K in labels:
        rows = lambda X: Mat([[X[i,j] for j in range(3)] for i in K])
        BK = rows(B)
        PK = Mat([[B[i,j]/n[i] for j in range(3)] for i in K])
        sub = Mat([[shape[i,j] for j in K] for i in K])
        # Exact projection onto the retained tangent space.
        L = Mat([[B[i,a] if j==i else 0 for j in K]+[rot[3*i+a,j] for j in range(3)]
                 for i in K for a in range(3)])
        LT = L.transpose()
        P = eye(63)-L*(LT*L).inv()*LT
        metric = P*(P*lift(sub)*P + eye(63)-P).inv()*P
        lam,U = np.linalg.eigh(numeric(metric))
        count = 0
        for ref in refs.values():
            Q = Mat([ref[p[i]] for i in K])
            X = Q*orthogonal(Q.transpose()*BK)
            t = tangent(X,PK)
            if t is None:
                continue
            h = max(dot(v,v).abs_upper().sqrt().upper() for v in t.tolist())
            centre = vector(t)
            y = U.T @ numeric(centre).ravel()
            lo,hi = 0.,1.
            for _ in range(32):
                cut = (lo+hi)/2
                if lam@((y/(1+cut*lam))**2) < .9986**2:
                    hi = cut
                else:
                    lo = cut
            c = P*midmat((U@(y/(1+hi*lam)))[:,None])
            x = norm(c-centre) + speed(1912)*shift
            if ((c.transpose()*metric*c)[0,0] < (1-shift)**2 and
                    (h+x)**2 + (x/A('.049'))**2 < 1):
                count += 1
        counts.append(count)
    return min(counts)


def certification(task, refs, frames):
    record, raw = task
    k = record['map']
    p = frames[k]
    B, n, _, shape, _, _ = polar(*projection(record, raw))
    positive((eye(25)*speed(k)**2 - shape)*65536)
    inv = shape.inv()
    V = B / MU.sqrt()
    e = sum((x-1)**2 for x in n).abs_upper().sqrt()
    good = []
    for label, ref in refs.items():
        P = Mat([ref[i] for i in p])
        X = P*orthogonal(P.transpose()*B)
        d = norm(X-B)
        require(2*MU > (2+e)**2, 'trace bound')
        gap = 2*MU - (2+e)**2 - (2*MU).sqrt()*d
        if not (gap > 0 and MU > (2+e)**2 + MU.sqrt()*d):
            continue
        angle = (2*MU).sqrt()*d / gap
        Y = V.transpose()*X
        delta = norm(Y - eye(3)*MU.sqrt()) + (2*MU/3).sqrt()*angle**2/2
        Z = X - V*Y
        T = Z.transpose()*inv*Z
        s = sum(T[i,i] for i in range(3)) + 2*delta**2
        if d + e < A('.48') and s < A('.95')**2:
            good.append((label, d+e, s))
    if k == 1912:
        count = direct(B,n,shape,selections(k),refs,p)
        if not count:
            print('No centre', record['leaf'], flush=True)
        return k, count, 0, 0
    require(len(good)>0, record['leaf'])
    _, d, s = min(good, key=lambda a: float(a[1]))
    return k, len(good), float(d.upper()), float(s.upper())


def main():
    refs = {label:reference(label) for label in NATIVE}
    frames = read_cases(False)[1]
    result = []
    for task in domains():
        result.append(certification(task, refs, frames))
    for k in sorted({k for k,*_ in result}):
        rows = [v for i,*v in result if i == k]
        print(k, len(rows), min(row[0] for row in rows), sum(row[0] for row in rows),
              max(row[1] for row in rows), max(row[2] for row in rows))
    for k, width in [(59,'.008'),(60,'.008'),(0,'.0068')]:
        u = A(width)*A(39).sqrt()
        x = speed(k)*u
        require(A('.95') + u < 1 and (A('.48') + x)**2 + (x/A('.049'))**2 < 1, 'entry')
    require(min(row[1] for row in result) > 0, 'coverage')
    print('Every leaf includes a reference centre for all eight charts.')


if __name__ == '__main__':
    main()
