"""Verify the finite-difference and matching bounds for five omitted points."""

import argparse
from fractions import Fraction as Q
import lzma
from pathlib import Path
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
# Breakpoints of the receiver chord and normalizations of the force difference.
STRIPS = (('.5838', '.63', '1.27'), ('.63', '.8', '1.30'), ('.8', '1.168', '1.43'))
C = '1.925'
SCALE = 1 << 42
U = Q('243.8127603')
IDS = (56, 57, 59, 60, 1320, 1911, 1912, 1921, 2028, 2450, 2464)
# Upper scores in ten-thousandths, in the same order as the maps.
UPPER = dict(zip(IDS, (9540,9600,9924,9962,9530,9850,9880,9160,9670,9450,9690)))
PERM = (24,20,18,16,23,22,21,11,19,9,17,7,15,14,13,12,3,10,2,8,1,6,5,4,0)


def require(ok, text):
    if not ok:
        raise ArithmeticError(text)


def words():
    old = {int(k): w for k, w in (s.split() for s in
           (ROOT/'closing/left.txt').read_text().splitlines())}
    require(set(old) == set(IDS) | {66, 13002487}, 'source list')
    return {k: old[k] for k in IDS}


def triples(k):
    """Yield the witness amount and five triples in the input graph labeling."""
    path = HERE/'certificates'/f'five{k}.xz'
    with lzma.open(path) as f:
        ident, word, count, tol = f.readline().decode().split()
        require(int(ident) == k and word == words()[k], 'map')
        for _ in range(int(count)):
            b, *z = map(int, f.readline().split())
            require(b > 0 and len(z) == 15 and len(set(z)) == 15, 'triples')
            yield b, tuple(zip(z[::3],z[1::3],z[2::3]))
        require(len(f.read()) == 9826*4, 'spline witness')


def scalars():
    require(Q('.812')**2 + Q('.584')**2 > 1, 'circumradius')
    require((1 - Q('.0082') / Q('4.35'))**2 > Q('.9962') >= Q(max(UPPER.values()),10000),
            'inverse margin')
    require(STRIPS[0][0] == '.5838' and STRIPS[-1][1] == '1.168' and
            all(a[1] == b[0] for a,b in zip(STRIPS,STRIPS[1:])), 'chord coverage')


def representatives(k):
    """Relabel before choosing a projection leaf when using the shorter list."""
    data = list(triples(k))
    require(len(data) == (16 if k==59 else 8), 'choice count')
    if k==59:
        rows = words()[59].split(',')
        require(sorted(PERM)==list(range(25)), 'permutation')
        for i,row in enumerate(rows):
            image = ''.join(chr(97+PERM[ord(x)-97]) for x in row)
            target = rows[PERM[i]]
            require(len(target)==len(row) and image in target*2, 'cyclic word')
        for (u,m),(v,n) in zip(data[:8],data[8:]):
            require(u==v and tuple(tuple(PERM[i] for i in t) for t in m)==n,
                    'automorphism partners')
    return data[:8]


def build(directory, stem):
    exe = directory/stem
    subprocess.run(['g++', '-std=c++20', '-O3', '-march=native', '-ffp-contract=off',
                    '-fno-fast-math', HERE/(stem + '.cpp'), '-o', exe], check=True)
    return exe


def geometry(directory, near):
    exe = build(directory, 'secant' if near else 'polar')
    for strip in STRIPS:
        cmd = [exe, '1', *strip, C] if near else [exe, *strip, C, '0']
        line = subprocess.check_output(cmd, text=True)
        require(' proved ' in line, 'incomplete subdivision')
        print(line.strip(), flush=True)


def energies(directory):
    exe = build(directory, 'price')
    data = words()
    records = sorted((HERE/'certificates').glob('five*.xz'))
    require({f.name for f in records} == {f'five{k}.xz' for k in IDS}, 'certificates')
    thresholds = []
    for k in data:
        graph = data[k].split(',')
        require(len(graph) == 25 and 5*max(map(len,graph)) < 46, 'retained face')
        name = directory/f'raw{k}'
        name.write_bytes(lzma.decompress((HERE/'certificates'/f'five{k}.xz').read_bytes()))
        choices = list(triples(k))
        representatives(k)
        line = subprocess.check_output([exe, name], text=True)
        label, n, amount, low, tol, _, cells = line.split()
        require(int(label) == k and len(choices) == int(n) and
                sum(b for b,_ in choices) == int(amount), 'header check')
        score = 1 + (U*SCALE-int(low)) / int(amount)
        require(score < Q(UPPER[k], 10000), (k,score))
        thresholds.append(score)
        print(line.strip(), flush=True)
    print('All eleven maps, largest score bound',max(thresholds))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--part', choices=['near','far','prices','all'], default='all')
    args = parser.parse_args()
    require(sys.byteorder=='little', 'host')
    scalars()
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        if args.part in ('prices','all'):
            energies(path)
        if args.part in ('near','all'):
            geometry(path, True)
        if args.part in ('far','all'):
            geometry(path, False)


if __name__ == '__main__':
    main()
