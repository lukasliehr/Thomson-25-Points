"""Greedily follow the more difficult child under the plain spline bound."""
from pathlib import Path
import argparse, os, subprocess
from adapt import ROOT

HERE=Path(__file__).resolve().parent
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('folder',type=Path)
    p.add_argument('keys',nargs='+')
    p.add_argument('--depth',type=int,default=22)
    p.add_argument('--trials',type=int,default=2)
    p.add_argument('--fromtag',default='one')
    a=p.parse_args()
    folder=a.folder.resolve()
    program=folder/'path'
    subprocess.run(['g++','-std=c++20','-march=native','-O3','-ffast-math','-fopenmp-simd','-mprefer-vector-width=512','-I',str(ROOT),str(HERE/'path.cpp'),'-o',str(program),'-lmvec','-pthread'],check=True)
    for k in a.keys:
        prefix=folder/k
        cmd=[str(program),str(prefix),str(prefix),str(prefix)+'.'+a.fromtag+'.raw',str(a.depth)]
        subprocess.run(cmd,check=True,env={**os.environ,'TRIALS':str(a.trials)})
