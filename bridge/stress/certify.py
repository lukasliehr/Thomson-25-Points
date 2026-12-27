"""Generate a candidate inequality from a floating fit, then run the independent integer check."""
from pathlib import Path
import numpy as np
import subprocess
import argparse, sys, lzma

HERE=Path(__file__).resolve().parent
from check import word,verify

def proposal(path,label=60):
    data=np.fromfile(str(path)+'.train')
    assert data.shape==(9840,) and not np.any(data[-14:]>1e-5)
    n=np.rint(data[:-14]*2**26)
    assert np.max(abs(n))<=2**27
    values=iter(Path(str(path)+'.atoms').read_text().split())
    assert int(next(values))==0
    centers=np.array([float(next(values))for _ in range(46*6)]).reshape(46,6)
    coeff=np.zeros((94,46))
    target=[]
    g=word(label).split(',')
    edges=[(i,j)for i in range(25)for j in range(i+1,25)if chr(97+j)in g[i]]
    faces=[]
    for i,group in enumerate(g):
        q=[ord(c)-97 for c in group]
        for j,k in zip(q,q[1:]+q[:1]):
            if i<min(j,k):faces.append((i,j,k))
    A=np.zeros((46,6,94))
    for f,ids in enumerate(faces):
        for j in range(3):
            A[f,j,ids[j]]=1
            r,t=ids[(j+1)%3],ids[(j+2)%3]
            A[f,j+3,25+edges.index(tuple(sorted((r,t))))]=1 if r<t else -1
    for i in range(46):
        target.append(int(next(values)));next(values)
        B=np.array([float(next(values))for _ in range(46*7)]).reshape(46,7)[:,:6]
        coeff[:,i]=np.einsum('fal,fa->l',A,B)/np.sum(A*A,axis=(0,1))
        assert np.max(abs(A@coeff[:,i]-B))<1e-8
    coeff*=np.array([float(next(values))for _ in range(46)])
    R=np.fromfile(str(path)+'.train.extra').reshape(94,46)
    coeff[:25]+=.00045*R[:25]
    coeff[25:]+=.002*R[25:]
    # Incorporate the .8 shift of the transfer features into the intercept.
    centers[:,3:]-=.8
    var=np.rint(coeff*2**42).astype(np.int64)
    const=np.rint(-np.einsum('fal,li,fa->fi',A,var,centers)).astype(np.int64)
    lines=['46']
    for i in range(46):
        lines.append(' '.join(map(str,[target[i],*var[:,i],*const[:,i]])))
    return n.astype('<i4').tobytes()+('\n'.join(lines)+'\n').encode()

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('folder',type=Path)
    p.add_argument('--map',choices=[59,60],type=int,default=60)
    p.add_argument('--cut',type=int,default=880)
    p.add_argument('--eps',type=int,default=50)
    a=p.parse_args()
    path=a.folder/f'{a.map}_e0_{a.cut}'
    payload=proposal(path,a.map)
    blob=a.folder/f'slab{a.map}_{a.cut}.xz'
    blob.write_bytes(lzma.compress(payload))
    verify(blob.read_bytes(),a.cut,a.eps,a.map)
