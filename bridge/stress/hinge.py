"""Generate closure inequalities from empirical face marginals, and fit their weights."""
import argparse, os, subprocess
from pathlib import Path
import numpy as np
from diagnose import HERE, moments, select

def atoms(path, args):
    mats=moments(path,1)
    rec=select(*mats,1,reg=args.reg,steps=args.steps)
    target=Path(str(path)+'.atoms')
    with target.open('w') as f:
        print(int(args.quadratic),file=f)
        np.savetxt(f,mats[2])
        for _,h,z,alpha in rec:
            d=np.abs(alpha)
            if args.floor:
                d+=args.floor
                d[h]=0.; d/=d.sum(); d[h]=1
            if not args.quadratic:
                d*=args.eps
            print(h,args.scale,file=f)
            np.savetxt(f,np.c_[z,d])
    return target

def execute(program,path,stem,source,atoms,args,**settings):
    env=dict(os.environ,ROUNDS=str(args.rounds),STEPS='125',PROX0='.002',START='1e-5')
    env.update({k:str(v)for k,v in settings.items()})
    name=str(path)
    cmd=[str(program),name,name+'.'+stem,name+'.'+source,str(atoms)]
    log=Path(name+'.'+stem+'.log')
    with log.open('w') as f:
        subprocess.run(cmd,stdout=f,env=env,check=True)
    print(path.name,stem,log.read_text().splitlines()[-1],flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('folder',type=Path)
    p.add_argument('cases',nargs='+')
    p.add_argument('--build',action='store_true')
    p.add_argument('--control',action='store_true')
    p.add_argument('--quadratic',action='store_true')
    p.add_argument('--steps',type=int,default=5)
    p.add_argument('--reg',type=float,default=1e-5)
    p.add_argument('--scale',type=float,default=.001)
    p.add_argument('--floor',type=float,default=.005)
    p.add_argument('--eps',type=float,default=.15)
    p.add_argument('--name',default='hinge')
    p.add_argument('--rounds',type=int,default=25)
    args=p.parse_args()
    program=args.folder.resolve()/'hinge'
    if args.build or not program.exists():
        subprocess.run(['g++','-O3','-march=native','-ffast-math','-std=c++20','-fopenmp-simd','-DHINGE',str(HERE/'fit.cpp'),'-o',str(program)],check=True)
    for case in args.cases:
        path=args.folder/case
        target=atoms(path,args)
        if args.control:execute(program,path,'baseline','control',target,args,MULT=0)
        execute(program,path,args.name,'control',target,args)
        data=np.fromfile(str(path)+'.'+args.name+'.extra')
        print('weights count', (data>0).sum(),'weight sum', data.sum()*args.scale,flush=True)
