"""Replay the 13002487 comparison with the enlarged projection thresholds."""
import argparse
import contextlib
from fractions import Fraction as Q
import io
import lzma
from pathlib import Path
import subprocess
import sys
import tempfile
import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0,str(ROOT))
from lens import union
from lens.check import require
from wide.entry import LIMITS, check

LABEL = 13002487


def verification(path, jobs, ledger):
    # The original projection verifier uses exactly the same projectors and
    # pair functions for both choices of local cutoffs.
    for l in LIMITS:
        check(l)
    domains = {}
    cases, old = union.load(path, {LABEL}, domains)
    require(domains.keys()==cases.keys()==old.keys(), 'complete cover')
    require(all(i==LABEL and b>0 for i,b,*_ in cases.values()), 'map and multipliers')
    require(union.words()[LABEL]==dict(r.split() for r in
            (ROOT/'closing/left.txt').read_text().splitlines())[str(LABEL)], 'word')
    keys = sorted(cases)
    if jobs:
        print('Replaying',len(keys),'regions',flush=True)
        with tempfile.TemporaryDirectory() as work:
            exe = Path(work)/'price'
            subprocess.run(['g++','-std=c++20','-O3','-march=native',
                            ROOT/'lens/price.cpp','-o',exe],check=True)
            with contextlib.redirect_stdout(io.StringIO()):
                result = union.replay(cases,exe,jobs)
        require(ledger == {k:m for k,(_,m) in result.items()}, 'integer ledger mismatch')
    require(ledger.keys()==cases.keys(), 'numerators')
    factors = {}
    energy = older = 0
    for k in keys:
        b = cases[k][1]
        q = (union.U-Q(ledger[k],1<<42))*Q(100000,b)+600*Q('5.1e-10')
        match = domains[k]['matches']
        cutoff = Q(sum(LIMITS[l]*w for l,_,w in match),100000*sum(w for _,_,w in match))
        energy += q <= 0
        older += q <= old[k]
        factors[k] = q/cutoff
    worst = max(factors,key=factors.get)
    print(len(keys),'regions,',energy,'by energy,',older-energy,'by earlier balls,',
          len(keys)-older,'by enlarged balls')
    print('Largest normalized bound',worst,factors[worst],float(factors[worst]))
    require(factors[worst]<=1, 'open comparison')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--inspect',action='store_true',help='read the ledger, skipping numerical replay')
    parser.add_argument('--jobs',type=int,default=4)
    args = parser.parse_args()
    require(sys.byteorder=='little' and 1<=args.jobs<=64,'environment')
    path = HERE/'local13002487.xz'
    cases,_ = union.load(path,{LABEL})
    data = lzma.decompress((HERE/'bounds.xz').read_bytes())
    ledger = dict(zip(sorted(cases),map(int,np.frombuffer(data,dtype='<i8')),strict=True))
    verification(path,0 if args.inspect else args.jobs,ledger)
    print('Inspection only. Integer bounds were read from the ledger.' if args.inspect
          else 'Full numerical replay passed.')


if __name__=='__main__':
    main()
