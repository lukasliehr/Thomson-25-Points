"""Two common frames of the eleven cyclic words, conditional on both new exclusions."""
from pathlib import Path
from itertools import combinations
from tempfile import TemporaryDirectory
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0,str(ROOT))
from refined.frame import verify, words, read, write, flip, parse, isomorphic, all_edges, require
from maps import key
from check import index

SITES = [(0,3),(0,6),(6,14),(7,17),(11,18),(11,20),(14,22)]
CHOICES = {56:(3,5), 57:(1,3), 59:(1,), 60:(), 1320:(6,), 1911:(4,),
           1912:(0,4), 1921:(4,6), 2028:(2,), 2450:(5,), 2464:(1,5)}


def candidate(data):
    require(data.keys()==CHOICES.keys(), 'word coverage')
    template = data[60]
    require(template==words(ROOT/'graphs/fullerenes.txt')[430], 'catalog 430')
    g = read(template)
    edges = {e[:2]: e for e in all_edges(g)}
    triangles = [{tuple(sorted(p)) for p in combinations(f,2)} for f,_ in parse(template)]
    require(len(triangles)==46 and all(len(set(SITES)&t)<=1 for t in triangles),
            'disjoint pairs of triangular cells')
    alt = [tuple(sorted(edges[e][2:])) for e in SITES]
    require(len(set(alt))==7 and not set(alt)&set(edges), 'diagonal choices')
    require(len(set(CHOICES.values()))==11 and max(map(len,CHOICES.values()))==2, 'distinct choices')
    require(set().union(*map(set,CHOICES.values()))==set(range(7)), 'all sites used')
    singletons = {p[0] for p in CHOICES.values() if len(p)==1}
    require(len(singletons)==5 and all(not p or singletons.intersection(p)
                                       for p in CHOICES.values()), 'five edge test')
    print('Candidate diagonal switches', list(zip(SITES,alt)))
    for i,changes in sorted(CHOICES.items()):
        h = g
        for j in changes:
            e = next(e for e in all_edges(h) if e[:2]==SITES[j])
            require(tuple(sorted(e[2:]))==alt[j], 'opposite vertices')
            h = flip(h,e)
        a,p,u = key(data[i])
        b,r,v = key(write(h))
        require(a==b,'canonical word')
        perm = [r[p.index(k)] for k in range(25)]
        isomorphic(data[i],write(h),perm,u*v)
        print(i, ''.join(str(int(j in changes)) for j in range(7)),
              ''.join(chr(97+k) for k in perm),u*v)
    # A single diagonal exchange out of 60 never reaches 1912.
    graph = index(data)
    adjacent = {j for j,_,_ in graph[60].values()}
    require(1912 not in adjacent, 'one-switch test')
    require({e:j for e,(j,_,_) in graph[1912].items()} ==
            {(17,23):1911, (20,23):1911}, 'all flips at the degree-seven word')
    require([i for i,row in enumerate(data[1912].split(',')) if len(row)==7]==[23],
            'degree-seven vertex')
    print('Five edges hitting every nonempty choice', [SITES[j] for j in sorted(singletons)])


def run(data):
    # Restrict the old order. The new candidate order is a separate choice.
    with TemporaryDirectory() as d:
        path = Path(d)/'frame'
        path.write_text(''.join(row for row in (ROOT/'refined/frame.txt').read_text().splitlines(True)
                                if int(row.split()[0]) in data))
        verify(data,path,6)
    candidate(data)


if __name__=='__main__':
    run(words(HERE.parent/'left.txt'))
