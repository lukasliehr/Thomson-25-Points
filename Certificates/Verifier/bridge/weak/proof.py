"""Verify direct Cartesian comparison shells from the stored matrices.

Requires the original eight-shell theorem and bridge/enlarge/verify.py.
A check restricted to a single label cannot prove an entry radius.
"""
import argparse
from copy import copy
from pathlib import Path
import tempfile
import subprocess
import sys
import time
import numpy as np

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from bridge.enlarge import gram, symmetry
from bridge.enlarge.verify import table
from bridge.weak import build, codec
from bridge.shards import stream
from softplus.proof import A, eye, positive, require
from wide import check, chart
from wide.entry import FLOORS
from chartplus.linear import center

WINDOWS={0:550,1:550,429:527,6066:527}
LOWS={0:475,1:475,429:456,6066:456}

def radii(caps):
    # A single threshold for the minimum of the four normalized log distances.
    # This leaves a 1e-5 gap for the restoring rotation.
    C=min((4*(1+(A(caps[l])/1000-A('.00001'))**2/4).log()/chart.kappa2(l)).lower()
          for l in chart.LABELS)
    require(0<C<1)
    result={}
    for l in chart.LABELS:
        require(C*chart.kappa2(l)<4*(1+(A(caps[l])/1000-A('.000009'))**2/4).log())
        result[l]=2*(1-(-C*chart.kappa2(l)/4).exp()).sqrt()
    return result


def affine(l,r):
    M=center(l)
    B=M.transpose()*M
    trace=sum(B[i,i] for i in range(3))
    floor=A(FLOORS[l])/1000
    positive(B-eye(3)*floor)
    m=sum(x*x for x in (B-eye(3)*(trace/3)).entries()).abs_upper().sqrt()
    gap=25-trace
    def accept(n):
        s=A(n)/100000
        e=max(gap.abs_upper(),(gap-s).abs_upper())
        den=(floor.sqrt()+(A(25)/3-A('.1934')-s).sqrt())**2
        return s+((m+A('.274')+A('.817')*s)**2+e**2/3)/den+gap<r**2
    low,high=20000,50000
    while low+1<high:
        mid=(low+high)//2
        if accept(mid):
            low=mid
        else:
            high=mid
    require(accept(low))
    return low


def verify_matrix(sh,nu,c):
    # Subtract nu (R^2 - ||z||^2), nonnegative throughout the comparison ball.
    require(0<=nu<=2 and all(0<=j<len(chart.lines(sh.l)) for j,_ in c[3]))
    symmetry.check_weights(*c[2:])
    tilted=copy(sh)
    tilted.energy=sh.energy-A(nu)*sh.high**2
    tilted.hessian=sh.hessian+eye(47)*(A(nu)/A('.3'))
    return tilted.prove(*c)


def cover(label,so,root,bundle,h,lo,jobs):
    sh=gram.Shell(label,so,table(label))
    require(A(lo)/1000 >= sh.low-A('1e-20') and lo<h<=chart.EDGES[label][-1])
    sh.low=A(lo)/1000
    sh.high=A(h)/1000
    sh.d=np.array([check.down((A(float(v))/sh.high)**2) for v in sh.sigma])
    signs=symmetry.certify(label)
    with stream(bundle) as f:
        proposals=[verify_matrix(sh,nu,c) for nu,c in codec.read(f)]
    n=len(proposals)
    require(n>0)
    q=symmetry.reflected(proposals,signs,high=sh.high)
    planes=check.halfspaces(label,sh.high,base=symmetry.folded_lines(label))
    require(np.min(planes[:,7])>0)
    order=[k*n+j for j in range(min(n,3)) for k in range(len(q)//n)]
    order+=sorted(set(range(len(q)))-set(order))
    require(sorted(order)==list(range(len(q))))
    header=[7,check.down(sh.high),len(planes),len(q),.00009,jobs,len(q)]
    inputs=np.concatenate([header,planes.ravel(),*[check.tensors(q[j]) for j in order]]).astype('<f8')
    path=root/'data'
    inputs.tofile(path)
    run=subprocess.run([root/'ordered',path,root/'failures','1'],text=True,capture_output=True)
    require(run.returncode in (0,1),('cover error',run.returncode,run.stderr))
    print(label,lo,h,n,'matrices',run.stdout.splitlines()[0],flush=True)
    require(run.returncode==0 and run.stdout.splitlines()[0].endswith(' open 0'),'incomplete cover')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--label',type=int,choices=chart.LABELS)
    p.add_argument('--jobs',type=int,default=1)
    p.add_argument('--bundles',type=Path,default=HERE/'tables')
    a=p.parse_args()
    require(a.jobs>0 and sys.byteorder=='little')
    gram.windows(610)
    with tempfile.TemporaryDirectory() as d:
        root=Path(d)
        so=gram.library(root)
        build.compile_to(root/'ordered')
        for label in chart.LABELS if a.label is None else [a.label]:
            t=time.monotonic()
            cover(label,so,root,a.bundles/f'{label}.bin',WINDOWS[label],LOWS[label],a.jobs)
            print('seconds',round(time.monotonic()-t,1),flush=True)
    if a.label is None:
        for l,r in radii(WINDOWS).items():
            from bridge.weak.limits import LIMITS
            require(r>A('.53030' if l<2 else '.50935'),'chord radius')
            require(LIMITS[l] == affine(l,r), 'published threshold')
            print('label',l,'radius',r,'projection units 1e-5',LIMITS[l])
    else:
        print('Partial label check only.')


if __name__=='__main__':
    main()
