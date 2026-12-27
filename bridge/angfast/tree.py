"""Generate a small sampled baseline tree. This does not verify the leaves."""
from bench import ROOT,HERE
import argparse, os, subprocess
from pathlib import Path
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('folder',type=Path)
    p.add_argument('keys',nargs='+')
    p.add_argument('--trials',type=int,default=2)
    p.add_argument('--cap',type=float,default=80)
    a=p.parse_args()
    folder=a.folder.resolve()
    program=folder/'tree'
    subprocess.run(['g++','-std=c++20','-march=native','-O3','-ffast-math','-fopenmp-simd','-mprefer-vector-width=512','-I',str(ROOT),str(HERE/'tree.cpp'),'-o',str(program),'-lmvec','-pthread'],check=True)
    for k in a.keys:
        cmd=[str(program),str(folder/k),str(folder/(k+'.tree')),str(a.cap)]
        subprocess.run(cmd,check=True,env={**os.environ,'TRIALS':str(a.trials)})
