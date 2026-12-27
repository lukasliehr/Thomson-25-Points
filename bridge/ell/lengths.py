"""Reconstruct the retained twenty rows using 37 actual triangulation edges."""

from collections import Counter
from itertools import product
from functools import lru_cache
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT))

from bridge.ell.check import words, IDS, representatives, require
from bridge.ell.chart import (A, cross, dot, enclose, orientations,
                              gram_conditions, frame)
from bridge.rank.check import domains
from center.omitbox import square
from net.triangles import clip, edge
from net.boxes import rotation
from lens.union import points


@lru_cache(None)
def plan(k,index):
    """Output ordered pairs to measure and oriented attachment triples."""
    match = representatives(k)[index][1]
    K = set(range(25)) - {m for _,_,m in match}
    graph = [{ord(c)-97 for c in row} for row in words()[k].split(',')]
    faces = {f for f in orientations(k) if set(f)<=K}

    def extend(known, moves):
        while next_face := next(((a,b,c) for a,b,c in sorted(faces)
                                 if {a,b}<=known and c not in known), None):
            known.add(next_face[2])
            moves.append((*next_face,1))
        if known == K:
            return moves
        for c in sorted(K-known):
            parents = sorted(graph[c]&known)
            if len(parents)>=2:
                trial = extend(known|{c},moves+[(*parents[:2],c,0)])
                if trial is not None:
                    return trial

    best = None
    for a,b,c in sorted(faces):
        trial = extend({a,b,c},[(a,b,c,1)])
        if trial is not None:
            bits = sum(1-t[3] for t in trial)
            if best is None or bits < best[0]:
                best = (bits,trial)
            if bits == 0:
                break
    require(best is not None, ('no plan',k,index))
    bits, moves = best
    a,b = moves[0][:2]
    known = {a,b}
    measure = [edge(a,b)]
    for a,b,c,oriented in moves:
        require(a!=b and {a,b}<=known and c not in known, 'attachment')
        require(not oriented or (a,b,c) in faces, 'face')
        measure.extend((edge(a,c),edge(b,c)))
        known.add(c)
    require(known==K and len(measure)==len(set(measure))==37, 'dimension')
    require(all(v in graph[u] for u,v in measure), 'must be actual edges')
    return tuple(measure), tuple(moves), bits


def reconstruct(k,index,lengths,signs):
    """All labels in map order, with one supplied sign per free attachment."""
    measure,moves,bits = plan(k,index)
    require(len(signs)==bits and all(z in (-1,1) for z in signs), 'signs')
    require(set(measure)==set(lengths), 'input chords')
    signs = iter(signs)
    low, high = A('.5838'), A('1.168')
    dots = {e:1-square(clip(r,low,high))/2 for e,r in lengths.items()}
    a,b = moves[0][:2]
    t = dots[edge(a,b)]
    Y = {a:[A(1),A(0),A(0)], b:[t,(1-square(t)).sqrt(),A(0)]}
    for a,b,c,oriented in moves:
        t = clip(dot(Y[a],Y[b]), A('-.80'), A('.84'))
        x,y = dots[edge(a,c)], dots[edge(b,c)]
        den = 1-square(t)
        root = clip(den-square(x)-square(y)+2*t*x*y,A(0),A(1))
        f = 1 if oriented else next(signs)
        z = max(A(0),root.lower()).sqrt().union(root.upper().sqrt())
        Y[c] = [clip(((x-y*t)*u+(y-x*t)*v+f*z*w)/den,A(-1),A(1))
                for u,v,w in zip(Y[a],Y[b],cross(Y[a],Y[b]))]
    return Y


def test(record,index,lengths,signs,proposals):
    """One-sided test with trial directions placed in the reconstruction frame."""
    k = record['map']
    try:
        Y = reconstruct(k,index,lengths,signs)
        _,dots = enclose(k,Y,representatives(k)[index][1],proposals)
        p = frame()[k]
        gram = {edge(p[a],p[b]):v for (a,b),v in dots.items()}
        return gram_conditions(record,gram)
    except (ValueError, ArithmeticError, ZeroDivisionError):
        return 'open'


def examples():
    cases = {60:[0,1],59:[429],1320:[6066]}
    for row,_ in domains():
        k = row['map']
        if k not in cases:
            continue
        for label in cases.pop(k):
            P = points(label)[0].tolist()
            results = []
            for j,(_,matching) in enumerate(representatives(k)):
                pairs,moves,bits = plan(k,j)
                try:
                    X = rotation(P,*moves[0][:3])
                except ArithmeticError:
                    continue
                proposal = {m:X[m] for a,b,m in matching}
                lengths = {(a,b):(2-2*dot(P[a],P[b])).sqrt()+A(0,A('1e-17').upper())
                           for a,b in pairs}
                for signs in product([-1,1], repeat=bits):
                    result = test(row,j,lengths,signs,proposal)
                    if result!='open':
                        results.append((j,signs,result))
            require(results, ('no trial',label))
            print('Reference',label,'closed trial boxes',len(results))
    require(not cases,'trial coverage')


if __name__ == '__main__':
    require(2*(1-A('1.168')**2/2)**2-1 > A('-.80'),'base angle')
    require(1-A('.5838')**2/2 < A('.84'),'base angle')
    for k in IDS:
        choices = [plan(k,j)[2] for j in range(8)]
        require(max(choices)<=1, 'sign count')
        print(k,dict(Counter(choices)),sum(2**b for b in choices))
    examples()
