"""Numerical pilot for the exact closure inequalities. AVX-512 proof host only."""
import argparse, os, subprocess, sys
from pathlib import Path
from adapt import ROOT, header

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))

def build(folder,diag=False,source='bench.cpp',name='bench',extra=()):
    folder.mkdir(exist_ok=True,parents=True)
    header(folder/'fine.h',diag=diag,angular=True)
    program=folder/name
    flags=['-std=c++20','-march=native','-O3','-ffast-math','-fopenmp-simd','-mprefer-vector-width=512']
    subprocess.run(['g++',*flags,*extra,'-I',str(folder),'-I',str(ROOT),str(HERE/source),'-o',str(program),'-lmvec','-pthread'],check=True)
    return program

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('folder',type=Path)
    p.add_argument('keys',nargs='+')
    p.add_argument('--tag',default='one')
    p.add_argument('--fromtag',default='')
    p.add_argument('--build',action='store_true')
    p.add_argument('--diag',action='store_true')
    p.add_argument('--mobile',action='store_true')
    p.add_argument('--modes',nargs='+',default=['0.0.0','1.0.0','1.1.0','2.0.0'])
    args=p.parse_args()
    folder=args.folder.resolve()
    program='both' if args.diag else 'bench'
    if args.mobile:program+='-mobile'
    exe=build(folder,diag=args.diag,name=program,extra=['-DANG_TRAIN'] if args.mobile else []) if args.build else folder/program
    if args.keys==['build']:return
    from bridge.diagfast.bench import domain
    from closing.search import search
    search.set_limits(True)
    for k in args.keys:
        name=domain(folder,k)
        init=str(name)+('.'+args.fromtag+'.raw' if args.fromtag else '.start')
        env=dict(os.environ)
        if '_' not in k and not args.fromtag:
            for a,b in dict(START='5e-5',PROX0='.03',ROUNDS='36').items():env.setdefault(a,b)
        if args.fromtag:
            for a,b in dict(START='4e-6',PROX0='.0004',ROUNDS='6').items():env.setdefault(a,b)
        subprocess.run([exe,name,str(name)+'.'+args.tag,init,*args.modes],env=env,check=True)
if __name__=='__main__':main()
