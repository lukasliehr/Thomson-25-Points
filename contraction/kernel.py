"""Common outward-rounded matrix arithmetic for the 430 box tests."""
from pathlib import Path
import os, sys
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
from flint import arb as A, arb_mat as Mat, ctx
from itertools import combinations
import numpy as np
ctx.prec = 96
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'alternatives'))
from verify import references
from check import read_center, S, require

# Central labels in row 430, as in alternatives/branch.py
LABELS = [[22,5,4,18,9,3,1,10,21,8,6,23,0,17,19,2,7,14,12,15,20,16,24,13,11],
          [15,16,7,6,5,14,22,23,17,8,1,0,4,13,21,24,19,18,9,2,3,12,20,11,10]]
SELECTED = [[66,16,5,30,55], [16,66,30,44,5]]
vertices = range(25)
pairs = list(combinations(vertices,2))
rows = dict(line.split() for line in (HERE.parent/'graphs/fullerenes.txt').read_text().splitlines())['430']
edges = sorted((i,ord(c)-97) for i,a in enumerate(rows.split(',')) for c in a if ord(c)-97>i)
require(len(edges)==69)

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def cross(x,y):
    return [x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3)]

def eye(n):
    m=Mat(n,n)
    for i in range(n):
        m[i,i]=1
    return m

def numeric(M):
    return np.array(M.tolist(),dtype=float)

def midmat(x):
    return Mat(x.tolist())

def positive(M):
    # The numerical factor is an untrusted witness. Verify the residual by rows.
    n=M.nrows()
    m=numeric(M)
    delta=min(1.e-6,np.min(np.diag(m))*1.e-6)
    L=midmat(np.linalg.cholesky(m-delta*np.eye(n)))
    E=M-L*L.transpose()
    for i in range(n):
        require(E[i,i]>sum(abs(E[i,j]) for j in range(n) if i!=j), 'nonpositive row')

def norm(M,b):
    if M.nrows()<M.ncols():
        M=M.transpose()
    positive(eye(M.ncols())*(A(b)**2)-M.transpose()*M)

def central(label):
    def from_I(v):
        return A(v.lo,v.hi-v.lo)/S
    p,t=(read_center()[:2] if label==0 else references(9050))
    m=LABELS[label]
    P=[[from_I(x) for x in p[m.index(i)]] for i in vertices]
    T=[[from_I(x) for x in t[2*m.index(i//2)+i%2]] for i in range(50)]
    R=Mat([cross(P[i//2],T[i]) for i in range(50)])
    D=Mat(69,50)
    for k,(i,j) in enumerate(edges):
        r=(2-2*dot(P[i],P[j])).sqrt()
        for a,b in [(i,j),(j,i)]:
            for c in (2*a,2*a+1):
                D[k,c]=-dot(T[c],P[b])/r
    H=D.transpose()*D+R*R.transpose()
    inv=H.inv()*D.transpose()
    return P,T,R,D,inv
