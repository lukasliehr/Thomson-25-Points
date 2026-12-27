"""Small Gram proposals. All decoded matrices are subject to the full identity and residual checks."""
from pathlib import Path
import math
import sys
import lzma
import json
import numpy as np

ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT))
from wide import check
from softplus.proof import require

N=47
K=1128
T=1176
# Coefficients in the unnormalized monomial basis, before the common UNIT^2.
D=np.r_[check.HEAD,np.full(N,.7071),1/check.DM]
Z=1+N
i,j=np.triu_indices(N)
u,v=np.triu_indices(K)
# One free shift per stiff monomial in degree 3 and 4. Set one pairing to
# zero, choosing (a,bc) or (ab,cd) in sorted order. The proof checker
# restores its own exact representation, so the discarded bits are not trusted.
idx=np.empty((N,N),int)
idx[i,j]=idx[j,i]=np.arange(K)
a,b,c,d=np.sort(np.array([i[u],j[u],i[v],j[v]]),axis=0)
q1,q2=idx[a,b],idx[c,d]
qkeep=(d<7)|(u!=q1)|(v!=q2)
XU,XV=(Z+u[qkeep],Z+v[qkeep])
QU,QV=(Z+q1[qkeep],Z+q2[qkeep])
qstiff=d[qkeep]>=7
r,t=np.indices((N,K)).reshape(2,-1)
a,b,c=np.sort(np.array([r,i[t],j[t]]),axis=0)
ckeep=(c<7)|(r!=a)
CU,CV=(1+r[ckeep],Z+t[ckeep])
RU,RV=(1+a[ckeep],Z+idx[b[ckeep],c[ckeep]])
cstiff=c[ckeep]>=7
wflag=j<7
U=np.r_[np.zeros(8+K,int),1+i[wflag],CU,XU]
V=np.r_[np.arange(8),Z+np.arange(K),1+j[wflag],CV,XV]
SU=np.r_[np.zeros(8+K+wflag.sum(),int),RU,QU]
SV=np.r_[np.zeros(8+K+wflag.sum(),int),RV,QV]
ST=np.r_[np.zeros(8+K+wflag.sum(),bool),cstiff,qstiff]
scale=D[U]*D[V]
reference=D[SU]*D[SV]*ST
II,JJ=np.tril_indices(N)
MAGIC=b'N25 weak 1\n'

def canonical(M):
    return M[U,V]*scale - M[SU,SV]*reference

def quantized(M,G,bits=21):
    f=np.r_[np.rint(canonical(M)*2.**bits),np.rint(G[II,JJ]*2.**29)]
    require(np.max(np.abs(f))<2**30)
    return f.astype('<i4')

def restore(t,bits):
    M,G=np.zeros((T,T)),np.zeros((N,N))
    M[U,V]=M[V,U]=t[:len(U)]*(2.**-bits)/scale
    G[II,JJ]=G[JJ,II]=t[len(U):]*(2.**-29)
    return M,G

def encode(x,preset=1):
    y=((x<<1) ^ (x>>31)).astype('<u4').view(np.uint8).reshape(-1,4).T
    return lzma.compress(y.tobytes(),preset=preset)

def decode(data):
    y=np.frombuffer(lzma.decompress(data),dtype=np.uint8).reshape(4,-1)
    z=np.ascontiguousarray(y.T).view('<u4').ravel()
    require(len(z)==len(U)+K,'Gram archive length')
    return ((z>>1) ^ (np.uint32(0)-(z&1))).view('<i4')

def write(handle,t,parents,bits,m,nu,preset=1):
    best=-1
    prior=np.zeros_like(t)
    key=np.sum(np.abs(t[::50]).astype(float)**.5)
    for k,(b,y) in enumerate(parents):
        if b!=bits:continue
        loss=np.sum(np.abs(t[::50]-y[::50]).astype(float)**.5)
        if loss<key:best,prior,key=k,y,loss
    data=encode(t-prior,preset)
    label=[len(data),best,bits,float(nu).hex(),float(m[-1]).hex(),
           [[k,float(v).hex()] for k,v in enumerate(m[:-1]) if v>0]]
    handle.write(json.dumps(label,separators=(',',':')).encode()+b'\n')
    handle.write(data)
    parents.append((bits,t))
    return len(data)

def read(handle):
    require(handle.readline()==MAGIC,'Gram archive format')
    parents=[]
    while row:=handle.readline():
        n,j,bits,x,y,z=json.loads(row)
        require(0<n<=64*1024*1024 and 0<=bits<=32 and -1<=j<len(parents))
        t=decode(handle.read(n))
        if j>=0:
            b,p=parents[j]
            require(bits==b)
            t+=p
        parents.append((bits,t))
        nu,mu=float.fromhex(x),float.fromhex(y)
        require(0<=nu<=2 and 0<=mu<=2)
        pairs=[(k,float.fromhex(v)) for k,v in z]
        yield nu,(*restore(t,bits),mu,pairs)
