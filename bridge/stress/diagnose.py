"""Generate and inspect approximate marginal distributions of a smoothed bound."""
import os
import subprocess
import sys
import argparse
from pathlib import Path
import numpy as np
from scipy.linalg import cho_factor, cho_solve, eigh

HERE=Path(__file__).resolve().parent

def moments(path,degree):
    word=Path(str(path)+'.domain').read_text().splitlines()[0].split(',')
    edges=[(i,j)for i in range(25)for j in range(i+1,25)if chr(97+j)in word[i]]
    faces=[]
    for i,group in enumerate(word):
        q=[ord(c)-97 for c in group]
        for j,k in zip(q,q[1:]+q[:1]):
            if i<min(j,k):
                faces.append((i,j,k))
    L=3+3*degree
    A=np.zeros((len(faces),25+len(edges)*degree,L))
    means=np.zeros((len(faces),L))
    C=np.zeros((len(faces),L,L))
    data=np.loadtxt(str(path)+'.marg')
    by_face={}
    for i,row in enumerate(data):
        if row[0]>=0:by_face.setdefault(tuple(row[:3].astype(int)),[]).append(i)
    for f,ids in enumerate(faces):
        samples=data[by_face[ids]]
        r=samples[:,3:6]
        w=samples[:,6]
        w/=w.sum()
        v=r*r
        s=np.arcsin((v.sum(axis=1,keepdims=True)-2*v)*r/(np.prod(r,axis=1,keepdims=True)*np.sqrt(4-v)))
        ang=s.sum(axis=1,keepdims=True)-s
        z=.8-r
        X=np.hstack([ang]+[z**k for k in range(1,degree+1)])
        A[f,ids,range(3)]=1
        for n in range(3):
            i,j=ids[(n+1)%3],ids[(n+2)%3]
            e=edges.index(tuple(sorted((i,j))))
            for k in range(degree):
                A[f,25+e*degree+k,3+3*k+n]=1 if i<j else -1
        means[f]=w@X
        X-=means[f]
        C[f]=(X.T*w)@X
    target=np.zeros(A.shape[1])
    target[:25]=2*np.pi
    resid=target-np.einsum('fal,fl->a',A,means)
    mean=means+np.einsum('fal,a->fl',A,resid/np.einsum('fal,fal->a',A,A))
    C+=np.einsum('fi,fj->fij',mean-means,mean-means)
    return A,C,mean,means

def select(A,C,mean,means,degree,reg=1e-8,steps=6):
    F,d,L=A.shape
    V=np.linalg.cholesky(C+reg*np.eye(L))
    AC=A@V
    H=np.einsum('fal,fbl->ab',AC,AC,optimize=True)
    records=[]
    for i in range(F):
        v=eigh(AC[i].T@np.linalg.solve(H,AC[i]))[1][:,-1]
        q=np.linalg.solve(H,AC[i]@v)
        for k in range(steps+1):
            z=np.einsum('fal,a->fl',AC,q)
            t=np.linalg.norm(z,axis=1)
            scale=t[i]
            t[i]=0
            s=t.sum()
            ratio=s/scale
            if k==steps or scale<1e-10:break
            t=t+2e-6*scale
            t[i]=s
            B=(AC/np.sqrt(t[:,None,None])).transpose(1,0,2).reshape(d,-1)
            H1=B@B.T
            w=cho_solve(cho_factor(H1),AC[i])
            v=eigh(AC[i].T@w)[1][:,-1]
            q=w@v
        z=np.einsum('fal,a->fl',A,q)
        t=np.sqrt(np.einsum('fi,fij,fj->f',z,C,z))
        scale=t[i]; t[i]=0; s=t.sum()
        alpha=(t+1e-5*scale)
        alpha[i]=0
        alpha/=alpha.sum()
        alpha[i]=-1
        records.append((s/scale,i,z/scale,alpha))
    return sorted(records,key=lambda e:e[0])

def generate(path,exe):
    name=str(path)
    subprocess.run([str(exe),name,name+'.marg',name+'.control'],check=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('folder',type=Path)
    p.add_argument('cases',nargs='+')
    p.add_argument('--degrees',type=int,nargs='+',default=[1,2])
    p.add_argument('--build',action='store_true')
    p.add_argument('--reg',type=float,default=1e-8)
    args=p.parse_args()
    program=args.folder.resolve()/'report'
    if args.build or not program.exists():
        subprocess.run(['g++','-O3','-march=native','-ffast-math','-std=c++20','-fopenmp-simd',str(HERE/'report.cpp'),'-o',str(program)],check=True)
    for case in args.cases:
        path=args.folder/case
        if not Path(str(path)+'.marg').exists():generate(path,program)
        for deg in args.degrees:
            mats=moments(path,deg)
            rec=select(*mats,deg,reg=args.reg)
            print(case,'degree',deg,'abs mismatch',np.max(np.abs(mats[2]-mats[3])),'ratios',np.round([z[0]for z in rec],3),flush=True)
