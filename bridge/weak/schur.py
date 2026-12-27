"""Numerical study of local positivity with exact mixed monomials imposed after a Schur step."""
from pathlib import Path
import pickle
import sys
import time
import ctypes
import os
import numpy as np
from scipy.linalg import solve
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT))
sys.path.insert(0,str(ROOT/'bridge/enlarge'))
import gram
from bridge.shells import schur as old
from wide import chart,check
from softplus.proof import A
from wide.search.model import Model
I,J,L=old.I,old.J,old.L
T=1176
D=40
SEED=ROOT/'work'/'enlarge'
WORK=ROOT/'work'/'weak'
ij=np.triu_indices(7)
d=np.where(ij[0]==ij[1],1.,2.)
np.set_printoptions(precision=5,suppress=True,linewidth=150)

def W(t):
    return np.c_[np.ones(len(t)),t,d*t[:,ij[0]]*t[:,ij[1]]]


def polvalue(p,t):
    y=np.c_[t,np.ones(len(t))]
    i=np.array([[*k,*([7]*(4-len(k)))] for k in p])
    return (y[:,i[:,0]]*y[:,i[:,1]]*y[:,i[:,2]]*y[:,i[:,3]])@np.array(list(p.values()))


def load(label,cap=610,source=None):
    gram.windows(cap)
    sh=gram.Shell(label,ctypes.CDLL(str(SEED/'general.so')),np.load(SEED/f'direct{label}_{cap}.npy'))
    source=source or SEED/f'statexsafe{label}_{cap}_{float(sh.high)}_0.npz'
    cert=gram.state(source)
    p=sh.prove(*cert)
    M=old.assemble(sh,*cert)
    return sh,cert,p,M

def estimate(sh,cert,p,M,n=10000,write=True):
    label=sh.l
    model=Model(label,1)
    rng=np.random.default_rng(42)
    a,N,b=model.planes[:,:7],model.planes[:,7:],model.offsets
    high,low=model.high,model.low
    w=np.concatenate([model.weak_points(rng,n),model.weak_points(rng,n//3,size=low)])
    reps=SEED/f'safereps{label}_610.npy'
    if reps.exists():w=np.vstack((w,np.load(reps)[:,:7]))
    v=polvalue(p,w/high)
    E=M[np.ix_(I,I)]
    H=M[np.ix_(L,L)]
    U=M[np.ix_(I,L)]
    D0=M[np.ix_(J,L)]
    P=M[np.ix_(I,J)]
    C=M[np.ix_(J,J)]
    m,g,mu,pairs=cert
    sig=sh.sigma
    G=g*.45**2/np.outer(sig,sig)
    M0=np.r_[I,J]
    R=M[np.ix_(M0,L)]
    S=M[np.ix_(M0,M0)]-R@solve(H,R.T,assume_a='pos')
    CC=S[36:,36:]
    oc=S[:36,:36]-S[:36,36:]@solve(CC,S[36:,:36],assume_a='pos')
    e=W(w/sig[:7])
    v_s=v+np.sum((e@oc)*e,axis=1)
    fail=np.nonzero(v_s<=.004)[0]
    print('ranges',np.quantile(v,[0,.001,.01,.025,.1,.25,.5,.75,1]),'failed',sum(v<0),'count',len(v))
    print('Schur',np.quantile(v_s,[0,.001,.01,.025,.1,.25,.5,.75,1]),'failed',sum(v_s<0),'to test',len(fail))
    print('mu',mu,'lambda',pairs,'gamma',np.linalg.eigvalsh(G)[[0,6,9,30,46]])
    print('M',np.linalg.eigvalsh(M)[[0,6,47,357,-1]],'H',np.linalg.eigvalsh(H)[[0,6,47,-1]])
    if len(fail)==0:return
    v,e,w=v[fail],e[fail],w[fail]
    t=np.c_[np.ones(len(w)),2*w/sig[:7]]
    room=high**2-(w*w).sum(1)
    oldlam=np.zeros(len(b))
    for j,c in pairs:oldlam[j]=c
    distance=w@a.T-b
    print('failed norm',np.quantile(np.linalg.norm(w,axis=1),[0,.01,.1,.5,.9,1]))
    for hshift in [0,.5,1.]:
        u=e@U*hshift
        K=np.einsum('mi,ikjl,mj->mkl',t,CC.reshape(8,40,8,40),t,optimize=True)
        b0=(1-hshift)*S[:36,36:]+hshift*P
        g=np.einsum('mij,mi->mj',(e@b0).reshape(-1,8,40),t)
        a0=v+(e*((1-hshift)**2*(e@S[:36,:36])+(1.-(1.-hshift)**2)*(e@E))).sum(1)
        if hshift:
            # add 2 <U^T W,h> to linear-in-s block
            i,j=np.triu_indices(40)
            K[:,i,j]+=2*u
            K[:,j,i]=K[:,i,j]
        g/=sig[7:];K/=np.outer(sig[7:],sig[7:])
        eig,V=np.linalg.eigh(K)
        print('shift',hshift,'eig',np.quantile(eig[:,0],[0,.01,.1,.25,.5,1]))
        KA=K+mu*np.eye(40)
        a0+=mu*((w*w).sum(1)-low**2)-distance@oldlam
        g-=.5*oldlam@N
        EVAL=eig+mu
        lam=np.zeros((len(w),len(b)))
        radius=np.zeros(len(w));L2=low**2-(w*w).sum(1)
        # Exact projection onto the annulus for each quadratic, then add nonnegative line multipliers.
        gain=a0*0.-np.inf
        for rep in range(8):
            gr=(V.transpose(0,2,1)@(g+.5*lam@N)[:,:,None])[:,:,0]
            rr=np.maximum(0,(EVAL[:,0]>0))*np.sum((gr/np.maximum(EVAL,1e-12))**2,axis=1)
            r=np.where((EVAL[:,0]>0)&(rr<L2),L2,room)
            lo=-EVAL[:,0]+1e-8
            hi=np.maximum(0,lo)+4./np.maximum(.05,np.sqrt(np.maximum(0,room)))
            for _ in range(24):
                mid=.5*(lo+hi)
                inside=np.sum((gr/(EVAL+mid[:,None]))**2,axis=1)<r
                hi=np.where(inside,mid,hi)
                lo=np.where(inside,lo,mid)
            theta=np.where(r==room,np.maximum(0,hi),np.minimum(0,hi))
            inv=1/(EVAL+theta[:,None])
            val=a0+np.sum(lam*distance,axis=1)-theta*np.where(theta<0,L2,room)-(gr**2*inv).sum(1)
            gain=np.maximum(gain,val)
            if rep in (0,1,7):print('rep',rep,'gain',np.quantile(gain,[0,.01,.1,.25,.5,.9,1]),'fail',np.sum(gain<0), 'theta',np.quantile(theta,[0,.01,.1,.9,.99,1]),flush=True)
            if rep==7:break
            x=-(V@(gr*inv)[:,:,None])[:,:,0]
            grad=distance+x@N.T
            ii=np.arange(len(w))
            j=np.argmax(np.where(lam>0,abs(grad),grad),axis=1)
            nn=N[j]
            y=(V.transpose(0,2,1)@nn[:,:,None])[:,:,0]
            delta=2*grad[ii,j]/np.maximum(1e-8,(y*y*inv).sum(1))
            lam[ii,j]+=np.clip(delta,-lam[ii,j],1)
        if write and hshift==0:
            np.savez(WORK/'example.npz',S=S,G=G,v=v,w=w,e=e,mu=mu,lam=oldlam,sig=sig,normal=N,d=distance,loss=gain)
    return gain
if __name__=='__main__':
    sh,cert,p,M=load(0)
    estimate(sh,cert,p,M,n=3500)
