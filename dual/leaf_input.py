"""Extract the requested map's leaves in preorder. Used for numerical diagnostics."""
from pathlib import Path
import lzma,sys,io,struct
import numpy as np
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root))
from enclosure.codec import decode,LENGTH
def extract(idx,path):
 data=io.BytesIO(decode(lzma.decompress((root/'enclosure/difficult.xz').read_bytes())))
 rows=[]
 def visit(index,cuts):
    z=data.readline().split()
    if z[0]==b'S':
        i,t=map(int,z[1:])
        visit(index,cuts+[(i,t,0)])
        visit(index,cuts+[(i,t,1)])
    elif z[0]==b'L':
        raw=data.read(4*LENGTH)
        if index==idx:rows.append((cuts,raw))
    else: raise ValueError('bad tree')
 for _ in range(int(data.readline())):visit(int(data.readline()),[])
 with open(path,'wb') as f:
    for no,(cuts,raw) in enumerate(rows):
        f.write(struct.pack('<ii',no,len(cuts)))
        for c in cuts:f.write(struct.pack('<iii',*c))
        f.write(raw)
 return len(rows)
if __name__=='__main__':extract(int(sys.argv[1]),sys.argv[2])
