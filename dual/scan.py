"""Numerical comparison on a range of leaves. No verification role."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse,subprocess,os
from leaf_input import extract
HERE=Path(__file__).resolve().parent
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--index',type=int,default=60)
    parser.add_argument('--start',type=int,default=0)
    parser.add_argument('--stop',type=int)
    parser.add_argument('--step',type=int,default=10,choices=[5,10,20])
    args=parser.parse_args()
    words=dict(s.split() for s in (HERE.parent/'enclosure/left.txt').read_text().splitlines())
    with TemporaryDirectory(dir=HERE) as tmp:
        tmp=Path(tmp); binary=tmp/'leaves'
        n=extract(args.index,binary)
        if not n: raise ValueError('This ID has no adaptive lower-bound tree')
        prog=tmp/'scan'
        subprocess.run([os.environ.get("CXX","g++"),"-std=c++20","-Ofast","-march=native",str(HERE/"leaves.cpp"),"-o",prog],check=True)
        subprocess.run([prog,binary,str(args.step),str(args.start),str(args.stop or n),"0","1"],check=True,text=True,input=f"{args.index} {words[str(args.index)]}\n")
