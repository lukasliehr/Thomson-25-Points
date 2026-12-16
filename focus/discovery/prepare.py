"""Optional sampling and warm starts, independent of the proof checker."""
from pathlib import Path
import numpy as np
import sys,lzma
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'tube'))
from centers import read, dot, Mat
for i in [0,1]:
 P,_,_,_,E=read(i)
 vals=[(u,v,round(10**8*float(dot(P[u],P[v])))) for u,v in E]
 Path('t'+str(i)).write_text(''.join(f'{u} {v} {w}\n' for u,v,w in vals))
 if not i:
    raw=lzma.decompress((root/'cells/aggregate.xz').read_bytes()).split(b'\n',70)
    assert np.max(np.abs([j[-1]-int(k.split()[-1]) for j,k in zip(vals,raw[1:70])]))<=1
    old=np.frombuffer(raw[-1],dtype='<i4')/2**22
    a=old[5225:].reshape(69,5)
    b=np.zeros((69,29))
    b[:,:3]=a[:,:3]; b[:,15:17]=a[:,3:5]
    np.r_[old[:5225],b.ravel()].tofile('old')


f=(root/'consistency/fit.h').read_text()
assert f.count('coef[e][L]=1;')==1
f=f.replace('struct Solver {','double lin[300],quad[300],offset;\nstruct Solver {').replace('coef[e][L]=1;', 'coef[e][0]+=lin[e];coef[e][1]+=quad[e];coef[e][L]=1;').replace('return -value-U;', 'return -value-U-offset;').replace('return val;','return val+offset;')
Path('fit.h').write_text('#pragma once\n'+f)
d=(root/'frontier/domain.h').read_text().replace('../consistency/fit.h','fit.h')
Path('domain.h').write_text(d)

sys.path.insert(0,str(root/'enclosure'))
from codec import decode,LENGTH
from io import BytesIO
H=Mat(read(0)[0])
H=H*(H.transpose()*H).inv()*H.transpose()
np.savetxt('hmat',np.array(H.tolist(),float))
words=dict(l.split() for l in (root/'enclosure'/'left.txt').read_text().splitlines())
body=lzma.decompress((root/'focus'/'alignment.xz').read_bytes()).split(b'\n\n',1)[1]
s=BytesIO(decode(body))
Path('start').mkdir(exist_ok=True)
with open('cases','w') as allcases,open('rows_all','w') as rows:
    for _ in range(int(s.readline())):
        i,p=s.readline().decode().split()
        _,b,eps=s.readline().split()
        a=np.frombuffer(s.read(4*LENGTH),'<i4')
        (a/2**26).tofile(Path('start')/i)
        print(i,words[i],p,file=allcases)
        if i in {'59','60'}:
            for j in range(25):print(i,words[i],p,1<<j,file=rows)

# Provide all 875 one-bit objectives left after the two original row checks.
remaining={r.split()[0] for r in (root/'rigorous/left.txt').read_text().splitlines()}-{'59','60'}
with open('rows_remaining','w') as f:
    for l in Path('cases').read_text().splitlines():
        if l.split()[0] in remaining:
            for j in range(25):
                print(l,1<<j,file=f)
