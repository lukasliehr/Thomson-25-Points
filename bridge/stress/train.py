"""Refit all closure directions. A fine-grid rescore is available independently."""
import argparse, os, subprocess
from pathlib import Path
import numpy as np
from hinge import HERE, atoms, execute

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('folder',type=Path)
    p.add_argument('cases',nargs='+')
    p.add_argument('--build',action='store_true')
    p.add_argument('--reg',type=float,default=8e-5)
    p.add_argument('--scale',type=float,default=.003)
    p.add_argument('--eps',type=float,default=.02)
    p.add_argument('--name',default='train')
    p.add_argument('--source',default='sharp')
    p.add_argument('--rounds',type=int,default=16)
    p.set_defaults(quadratic=False,steps=5,floor=.005)
    args=p.parse_args()
    program=args.folder.resolve()/'train'
    if args.build or not program.exists():
        subprocess.run(['g++','-O3','-march=native','-ffast-math','-std=c++20','-fopenmp-simd','-DTRAIN',str(HERE/'fit.cpp'),'-o',str(program)],check=True)
    for case in args.cases:
        path=args.folder/case
        target=atoms(path,args)
        with target.open('a') as f:
            print(*(args.scale*np.fromfile(str(path)+'.'+args.source+'.extra')),file=f)
        execute(program,path,args.name,args.source,target,args,GRID=10,START='6e-6')
        execute(program,path,args.name+'.fine',args.name,target,args,LOAD=1,GRID=4,ROUNDS=0)
