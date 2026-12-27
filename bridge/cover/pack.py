"""Extract the original matrices used by the two outer-shell proofs."""
from pathlib import Path
import argparse
import lzma
import sys

import numpy as np

sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from bridge.cover.check import check, needed, sources


def pack(label, dest):
    src = check.HERE/'certificates'/f'{label}_1.xz'
    out = dest/src.name
    head, body = lzma.decompress(src.read_bytes()).split(b'\n',1)
    count, scales = head.split(b' ',1)
    n = int(count)
    keep = needed(label)
    width = check.T*(check.T+1)//2 + check.N*(check.N+1)//2
    size = 4*n*width
    rows = np.frombuffer(body[:size],np.uint8).reshape(4,n,width)
    lines = body[size:].splitlines(keepends=True)
    check.require(len(lines)==n and max(keep)<n)
    with lzma.open(out,'xb',preset=6) as f:
        f.write(str(len(keep)).encode()+b' '+scales+b'\n')
        f.write(rows[:,keep,:].tobytes())
        f.writelines(lines[i] for i in keep)
    original = ((i,c) for i,c in sources(label,None) if i in keep)
    for (i,c),(j,d) in zip(original,sources(label,dest),strict=True):
        check.require(i==j and c[2:]==d[2:] and np.array_equal(c[0],d[0])
                      and np.array_equal(c[1],d[1]),'exact archive comparison')
    print(label,n,'->',len(keep),'records,',src.stat().st_size,'->',out.stat().st_size,'bytes',flush=True)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('destination',type=Path)
    dest = parser.parse_args().destination
    dest.mkdir()
    for label in (0,1):
        pack(label,dest)
