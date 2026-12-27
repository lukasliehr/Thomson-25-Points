"""Round and validate proposals from the adaptive search. Only needed to make new data."""
import argparse
from adaptive import *
import codec
import pickle
from pathlib import Path
from sweep import List

def pack_one(label,cap,tag,bits,preset):
    folder=WORK/f'{label}_{tag}'
    sh=make_shell(label,cap)
    signs=symmetry.certify(label)
    sources=sorted(folder.glob('q*.npz'))
    print('start',label,len(sources),'retained entries',len(codec.U),flush=True)
    data=[];ps=[]
    with (folder/'trial.bin').open('wb') as out:
        out.write(codec.MAGIC)
        for k,path in enumerate(sources):
            st,nu=loadfile(path)
            for b in range(bits,28):
                t=codec.quantized(*st[:2],b)
                try:
                    p=prove(sh,cap,[*codec.restore(t,b),st[2]],nu)
                except (ArithmeticError,np.linalg.LinAlgError,ValueError):
                    continue
                ps.append(p)
                n=codec.write(out,t,data,b,st[2],nu,preset)
                print(label,k,b,n,flush=True)
                break
            else:raise ValueError(f'rounding failed {path}')
    x=List.__new__(List)
    x.sh=sh;x.signs=signs;x.dest=folder;x.raw=ps
    x.q=symmetry.reflected(ps,signs,high=A(cap)/1000)
    x.planes=check.halfspaces(label,sh.high,base=symmetry.folded_lines(label))
    open_=x.cover(1,.00012)
    if open_ is not None:raise ValueError(f'cover incomplete {len(open_)}')
    (folder/'trial.bin').replace(folder/'proof.bin')
    print('packed',folder,(folder/'proof.bin').stat().st_size,flush=True)

if __name__=='__main__':
    pack_one(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],int(sys.argv[4]),int(sys.argv[5]))
