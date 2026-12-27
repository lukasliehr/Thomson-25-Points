"""Verify the second direct shell. Requires proof.py with all four labels.

The same normalized closest chart is used in both tests. The earlier
shell excludes its entire radial interval, independently of whether
entry there was deduced from the uniform chord or projection test.
"""
import argparse
from pathlib import Path
import sys
import tempfile
import time

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from bridge.weak.proof import A, WINDOWS, LOWS, gram, chart, build, cover, radii, affine, require


CAPS={0:590,1:590,429:565,6066:565}
from bridge.weak.limits import OUTER as THRESHOLDS


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--label',type=int,choices=chart.LABELS)
    p.add_argument('--bounds',action='store_true',help='polar conversion only, after all label checks')
    p.add_argument('--jobs',type=int,default=1)
    p.add_argument('--bundles',type=Path,default=HERE/'outer')
    a=p.parse_args()
    require(a.jobs>0 and sys.byteorder=='little' and not (a.label is not None and a.bounds))
    gram.windows(610)
    if a.bounds:
        print('Polar calculations only. The four shell proofs are prerequisites.')
        return bounds()
    with tempfile.TemporaryDirectory() as d:
        root=Path(d)
        so=gram.library(root)
        build.compile_to(root/'ordered')
        for label in chart.LABELS if a.label is None else [a.label]:
            t=time.monotonic()
            lo=WINDOWS[label]-1
            require(LOWS[label]<lo and A(lo)/1000+A('4e-9')<A(WINDOWS[label])/1000)
            cover(label,so,root,a.bundles/f'{label}.bin',CAPS[label],lo,a.jobs)
            print('seconds',round(time.monotonic()-t,1),flush=True)
    if a.label is not None:
        print('Partial label check only.')
        return
    bounds()


def bounds():
    for l,r in radii(CAPS).items():
        require(r>A('.56588' if l<2 else '.54363'),'chord radius')
        require(THRESHOLDS[l]==affine(l,r),'outer projection cutoff')
        print('label',l,'radius',r,'projection units 1e-5',THRESHOLDS[l])


if __name__=='__main__':main()
