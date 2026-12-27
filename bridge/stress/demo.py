"""Reproduce the slow floating-point pilot on selected boxes. Run on a single processor."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
from prepare import setup, search

HERE = Path(__file__).resolve().parent

def run(program, domain, stem, source, **params):
    name = str(domain)
    args = [str(program), name, name+'.'+stem, name+'.'+source]
    env = {**os.environ, **{k:str(v) for k,v in params.items()}}
    with open(name+'.'+stem+'.log', 'w') as f:
        subprocess.run(args, check=True, stdout=f, env=env)
    text = Path(name+'.'+stem+'.log').read_text().splitlines()[-1]
    print(domain.name, stem, text, flush=True)

if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('folder',type=Path)
    p.add_argument('ids', nargs='+')
    p.add_argument('--wide',action='store_true')
    p.add_argument('--resume',action='store_true')
    p.add_argument('--rounds',type=int,default=40)
    p.add_argument('--build',action='store_true')
    p.add_argument('--name', default='plus')
    args = p.parse_args()
    args.folder.mkdir(exist_ok=True,parents=True)
    search.set_limits(args.wide)
    program = args.folder.resolve() / 'fit'
    if args.build or not program.exists():
        subprocess.run(['g++','-O3','-march=native','-ffast-math','-std=c++20','-fopenmp-simd',str(HERE/'fit.cpp'),'-o',str(program)],check=True)
    for k in args.ids:
        label,_,width=k.partition(':')
        domain = setup(args.folder, label, int(width) if width else None)
        if not (args.resume and Path(str(domain)+'.base').exists()):
            run(program, domain, 'base','start',ACTIVE=0,ROUNDS=40)
        common = dict(PROX0=.002,START=1e-5,ROUNDS=args.rounds)
        if not (args.resume and Path(str(domain)+'.control').exists()):
            run(program,domain,'control','base',ACTIVE=0,**common)
        run(program,domain,args.name,'base',ACTIVE=1,SCALE=.25,INIT=.002,BAR=.2,**common)
