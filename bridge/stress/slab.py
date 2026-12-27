"""Fit an angular-price certificate for one simple edge restriction on map 59 or 60."""
import argparse, os, shutil, subprocess
from pathlib import Path
import numpy as np
from demo import run
from hinge import HERE, atoms, execute
from diagnose import generate

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('folder',type=Path)
p.add_argument('cases',type=int,nargs='+')
p.add_argument('--reg',type=float,default=8e-5)
p.add_argument('--scale',type=float,default=.003)
p.add_argument('--eps',type=float,default=.002)
p.add_argument('--rounds',type=int,default=30)
p.add_argument('--edge',type=int,default=0)
p.add_argument('--map', choices=[59,60], type=int, default=60)
p.add_argument('--probe',action='store_true')
p.set_defaults(quadratic=False,steps=5,floor=.005)
args=p.parse_args()
folder=args.folder.resolve()
for x in args.cases:
    name=f'{args.map}_e{args.edge}_{x}'
    path=folder/name
    domain=(folder/f'{args.map}.domain').read_text().splitlines()
    domain[args.edge+1]=f'{x} 1175'
    Path(str(path)+'.domain').write_text('\n'.join(domain)+'\n')
    shutil.copyfile(folder/f'{args.map}.base',str(path)+'.base')
    a=np.loadtxt(folder/f'{args.map}.ref')
    a[:,0]=100
    np.savetxt(str(path)+'.ref',a)
    run(folder/'fit',path,'control','base',ACTIVE=0,ROUNDS=25,PROX0=.007,START=2e-5)
    if args.probe:continue
    generate(path,folder/'report')
    target=atoms(path,args)
    execute(folder/'hinge',path,'sharp','control',target,args)
    with target.open('a') as f:print(*(args.scale*np.fromfile(str(path)+'.sharp.extra')),file=f)
    execute(folder/'train',path,'train','sharp',target,args,GRID=8,START='5e-6')
    execute(folder/'train',path,'train.fine','train',target,args,LOAD=1,GRID=4,ROUNDS=0)
