"""Recompute the complete new map exclusions after the eleven-word stage."""
import argparse
import csv
from pathlib import Path
from tempfile import TemporaryDirectory
import sys
import time

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from finish.cover import replay, inspect, fast_build, words, require, positive


def ledger():
    with (HERE/'ledger.csv').open() as stream:
        rows=[tuple(map(int,row)) for row in list(csv.reader(stream))[1:]]
    require(rows and len(set(k for k,_,_,_ in rows))==len(rows),'duplicate map')
    return rows


def run(jobs,selected,complete=False):
    require(not complete or (jobs and not selected),'a complete proof needs every numerical check')
    initial={int(k):v for k,v in (s.split() for s in (HERE.parent/'bridge/left.txt').read_text().splitlines())}
    require(len(initial)==11 and initial.items()<=words().items(),'starting words')
    rows=ledger()
    require(set(selected or ())<=set(k for k,_,_,_ in rows),'no recorded map')
    with TemporaryDirectory() as root:
        programs={}
        for k,n,m,cap in rows:
            require(k in initial and n>0 and positive(m) and cap in (584,607),'ledger')
            if not jobs:inspect(HERE/'data'/f'{k}.n25',k,n)
            if jobs and (not selected or k in selected):
                if cap not in programs:
                    work=Path(root)/str(cap)
                    work.mkdir()
                    programs[cap]=fast_build(work,support=cap==584)
                start=time.time()
                found=replay(programs[cap],HERE/'data'/f'{k}.n25',jobs,k)
                require(found==(k,n,m),'independent ledger mismatch')
                print('Seconds',round(time.time()-start,1),flush=True)
            del initial[k]
    new=''.join(f'{k} {v}\n' for k,v in sorted(initial.items()))
    if jobs and not selected:
        print('Every complete cover in finish/ledger.csv verified.')
    else:
        print('Partial check. Some or all numerical inequalities were skipped.')
    require(new==(HERE/'left.txt').read_text(),'remaining words')
    require(not complete or not initial,'at least one triangulation remains open')
    print('Remaining triangulations for a different orbit' if jobs and not selected else 'Recorded remainder',
          len(initial),*sorted(initial))
    if complete:
        print('All eleven words covered on',sum(row[1] for row in rows),'regions.')
        print('Every minimizing configuration is in the candidate orbit, given the preceding theorems.')


if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--jobs',type=int,default=4)
    a.add_argument('--map',type=int,action='append')
    a.add_argument('--inspect',action='store_true')
    a.add_argument('--complete',action='store_true',help='require an empty remainder and full numerical replay')
    args=a.parse_args()
    require(sys.byteorder=='little' and 1<=args.jobs<=64)
    run(0 if args.inspect else args.jobs,args.map,args.complete)
