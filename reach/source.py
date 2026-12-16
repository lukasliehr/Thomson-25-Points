"""Checked data and charts for the interpolating references."""
from pathlib import Path
import sys
import importlib.util
HERE=Path(__file__).resolve().parent
PROJECT=HERE.parent
sys.path.insert(0,str(PROJECT/'tube'))
import centers
import geometry
import kernel
from kernel import A, Mat, require, dot, cross
def load_code(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module
tube=load_code("tube",PROJECT/"tube/verify.py")
def get(label):
    P,T,R,D,e=centers.read(0)
    Q=centers.read(1)[0]
    def vals(p):
        return [dot(p[i],p[j]) for i,j in e]
    p,q=vals(P),vals(Q)
    vector=[y-x for x,y in zip(p,q)]
    length=dot(vector,vector).sqrt()
    direction=[x/length for x in vector]
    t=(HERE/f"{label}.txt").read_text().splitlines()
    n=10**14
    w=A(int(t[0]))/n
    P,T=[],[]
    for row in t[1:]:
        a,b=map(int,row.split())
        k=A(2)/(n*n+a*a+b*b)
        P.append([k*n*n-1,k*n*a,k*n*b])
        T.extend([[-k*n*a,1-k*a*a,-k*a*b],[-k*n*b,-k*a*b,1-k*b*b]])
    require(len(P)==25)
    R=Mat([cross(P[i//2],T[i]) for i in range(50)])
    D=Mat(69,50)
    for k0,(i,j) in enumerate(e):
        for a,b in [(i,j),(j,i)]:
            for c in [2*a,2*a+1]:
                D[k0,c]=dot(T[c],P[b])
    return P,T,R,D,e,p,q,length,direction,w
