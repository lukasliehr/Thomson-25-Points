"""Remote-only floating-point experiments starting from the shared angle setup."""
import argparse
from pathlib import Path
import os, subprocess, sys
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0,str(ROOT))
from bridge.angfast.adapt import header
from bridge.stress import prepare
from closing.search import search

def build(folder):
    folder.mkdir(exist_ok=True, parents=True)
    header(folder / "fine.h", diag=True, angular=False)
    exe = folder / 'bench'
    subprocess.run(['g++','-std=c++20','-march=native','-O3','-ffast-math','-fopenmp-simd',
                    '-mprefer-vector-width=512','-I', str(folder), '-I', str(ROOT), str(HERE/'bench.cpp'),'-o',str(exe),'-lmvec'], check=True)
    return exe

def domain(folder, key):
    stem, _, width = key.partition(':')
    name = folder / (stem + ('_w'+width if width else ''))
    if not Path(str(name)+'.domain').exists():
        if name != prepare.setup(folder, stem, int(width) if width else None):
            raise ValueError(f'unexpected setup name for {key}')
        path = Path(str(name)+'.domain')
        lines = path.read_text().splitlines()
        num = int(stem.partition('_')[0])
        if num in [59,60]:
            nb = lines[0].split(',')
            edges = [(j,k) for j in range(25) for k in range(j+1,25) if chr(97+k) in nb[j]]
            for i in ([0] if num == 60 else [0,edges.index((20,24))]):
                l,h = map(int,lines[1+i].split())
                h = min(h, 880 if num == 60 else 885)
                if h <= l: raise ValueError(f'empty sibling {stem}')
                lines[1+i] = f'{l} {h}'
            path.write_text('\n'.join(lines)+'\n')
    return name

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folder',type=Path)
    parser.add_argument('keys',nargs='+')
    parser.add_argument('--build',action='store_true')
    parser.add_argument('--counts',nargs='+',type=int,choices=[0,*range(2,17)],default=[0,8])
    parser.add_argument('--tag',default='one')
    parser.add_argument('--fromtag',default='')
    args = parser.parse_args()
    f = args.folder.resolve()
    exe = build(f) if args.build else f/'bench'
    search.set_limits(True)
    for k in args.keys:
        name = domain(f,k)
        whole = '_' not in k and not args.fromtag
        env = dict(os.environ)
        if whole:
            for x,v in dict(START='4e-5',PROX0='.014',ROUNDS='36').items():env.setdefault(x,v)
        init = str(name)+(('.'+args.fromtag+'.raw') if args.fromtag else '.start')
        subprocess.run([exe, name, str(name)+'.'+args.tag, init, *map(str,args.counts)], env=env, check=True)
if __name__ == '__main__':main()
