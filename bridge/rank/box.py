"""A 39-variable unit-ball chart and a one-sided filter, conditional on check.py."""

from pathlib import Path
import sys
import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from bridge.rank.check import (A, Mat, columns, domains, dot, norm,
        numeric, polar, projection, read_cases, require, restricted, selections)
from net.boxes import reference, NATIVE
from net.price import choices
from net.inverse import propose
from lens.filter import gram_conditions
from anchors.box import enclose
from center.omitbox import square


def orthogonal(D):
    """Align the three columns. Only orthogonality is needed in the proof."""
    U, _, V = np.linalg.svd(numeric(D))
    cols = []
    for z in (U@V).T:
        x = list(map(A, z.tolist()))
        for y in cols:
            c = dot(x, y)
            x = [v-c*w for v,w in zip(x,y)]
        r = dot(x,x).sqrt()
        require(r > A('.9'), 'rotation')
        cols.append([v/r for v in x])
    return Mat(cols).transpose()


def vector(X):
    return Mat([[v] for row in X.tolist() for v in row])


def tangent(X, P):
    rows = []
    for x,p in zip(X.tolist(), P.tolist()):
        c = dot(x,p)
        if not c > 0:
            return None
        rows.append([v-c*w for v,w in zip(x,p)])
    return Mat(rows)


class Chart:
    def __init__(self, task, matching):
        record, raw = task
        k = record['map']
        B,n,_,kept,d,_ = polar(*projection(record, raw))
        require(d < A('.99') and 0 <= matching < 8, 'chart')
        K = selections(k)[matching]
        p = read_cases(False)[1][k]
        self.labels = [p[i] for i in K]
        self.matching = choices(8)[matching]
        self.record = record
        self.B = Mat([[B[i,j] for j in range(3)] for i in K])
        self.P = Mat([[B[i,j]/n[i] for j in range(3)] for i in K])
        self.embed, self.encode = restricted(B, columns(B,n), kept, K, embedding=True)
        gram = self.embed.transpose()*self.embed
        self.speed = max(sum(abs(x) for x in row).upper() for row in gram.tolist()).sqrt()

    def target(self, label):
        """Return one oriented reference on the retained rows in these labels."""
        ref = reference(label)
        X = Mat([ref[i] for i in self.labels])
        return X*orthogonal(X.transpose()*self.B)

    def test(self, box):
        """Check a box of 39 Arb intervals, with the matching score below .976.

        An open result requires further work. All eight choices must be kept.
        """
        require(len(box) == 39, 'input dimension')
        if sum(square(z) for z in box) > 1:
            return 'outside unit ball'
        centre = [z.mid() for z in box]
        radius = sum((z-t).abs_upper()**2 for z,t in zip(box,centre)).sqrt()
        midpoint = self.embed*Mat([[z] for z in centre])
        vals = (self.embed*Mat([[z] for z in box])).entries()
        t = Mat([vals[i:i+3] for i in range(0,63,3)])
        rows = [sum(square(x) for x in v) for v in t.tolist()]
        if any(z > 1-A('.50')**2 for z in rows):
            return 'outside polar cap'
        for label in NATIVE:
            y = tangent(self.target(label), self.P)
            if y is not None:
                # The aligned chord is bounded by the tangent error times
                # the largest inverse radial component along the segment.
                x = min(norm(t-y).upper(),
                        (norm(midpoint-vector(y)) + self.speed*radius).upper())
                h = max(dot(v,v).abs_upper().sqrt().upper() for v in y.tolist())
                if (x + h)**2 + (x/A('.049'))**2 < 1:
                    return 'local orbit'
        if not all(z < 1 for z in rows):
            return 'open'
        Y = {}
        for i,p,v,z in zip(self.labels,self.P.tolist(),t.tolist(),rows):
            c = (1-z).sqrt()
            Y[i] = [x + c*w for x,w in zip(v,p)]
        try:
            T = propose(Y, self.matching)
            sol = enclose(Y, self.matching, T, score_limit='.976')
            if sol is not None:
                dots = {e: 1 - s*s/2 for e,s in sol[1].items()}
                return gram_conditions(self.record, dots)
        except (ValueError, ArithmeticError, ZeroDivisionError):
            pass
        return 'open'


def examples():
    # The numerical centres only specify boxes. test() certifies each whole box.
    targets = {0, 1, 429, 6066}
    done = 0
    for task in domains():
        k = task[0]['map']
        for label in sorted(targets):
            if k != NATIVE[label]:
                continue
            for j in range(8):
                chart = Chart(task, j)
                u = (chart.encode*vector(chart.target(label))).entries()
                width = A('.008' if k in (59,60) else '.0068')
                require(sum(square(z) for z in u).sqrt() + width*A(39).sqrt() < 1,
                        'example box inside the unit ball')
                box = [x.mid() + A(0, width.upper()) for x in u]
                result = chart.test(box)
                require(result == 'local orbit', ('example', label, j, result, chart.speed))
                done += 1
            targets.remove(label)
    require(done == 32, 'examples')
    print('All 32 example boxes classified. No whole frontier leaf is claimed.')


if __name__ == '__main__':
    examples()
