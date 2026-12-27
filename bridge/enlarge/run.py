"""Exploratory models for the next local comparison. No numerical result here is a proof."""
from pathlib import Path
import sys
import time
import numpy as np
from scipy.optimize import minimize
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT))
from wide.search.model import Model, WEAK, N
from wide import chart, check
from wide.search.majorants import parts, remainder, monomials
WORK=ROOT/'work'/'enlarge'
WORK.mkdir(exist_ok=True,parents=True)
np.set_printoptions(precision=5,suppress=True,linewidth=150)
I,J=np.triu_indices(25,1)
class FastModel(Model):
    def energy(self,z):
        V,Zi,Zj,r,cot=self.table
        q=(V@z).reshape(25,2)
        d=1+(q*q).sum(1)/4
        zi,zj=Zi@z,Zj@z
        cot=cot[:,0]
        D=1+cot*(zj-zi)+zi*zj
        inv=np.sqrt(d[I]*d[J])/r[:,0]/abs(D)
        alpha=(np.bincount(I,inv,minlength=25)+np.bincount(J,inv,minlength=25))/(4*d)
        g=V.T@(q*alpha[:,None]).ravel()-((inv/D*(zj-cot))@Zi+(inv/D*(zi+cot))@Zj).real
        return inv.sum()-243.812760299,g

def model(label=0,cap=620):
    chart.EDGES={l: (475 if l<2 else 456, (cap if l<2 else round(cap*469/490))) for l in chart.LABELS}
    chart.lines.cache_clear()
    return FastModel(label,1)

def descent(m,z):
    for weight in (3.,40.,2000.):
        z=minimize(m.penalized,z,args=(weight,),jac=True,method='L-BFGS-B',options=dict(maxiter=70,ftol=1e-12)).x
    return z

def initial(m, count=72):
    rng=np.random.default_rng(m.label)
    out=[]
    for i in range(count):
        z=rng.normal(size=N)/np.sqrt(np.maximum(m.modes,.15))
        z*=rng.uniform(m.low,m.high)/np.linalg.norm(z)
        out.append(descent(m,z))
    order=sorted(range(len(out)),key=lambda i:m.energy(out[i])[0])
    return np.array(out)[order]

def pair_coords(m, z):
    u=np.einsum("pdi,ni->npd",m.forms[:,:4],z)
    return u

def phi_parts(m, z):
    u=pair_coords(m,z)
    x,v,C,D,y,t=parts(m.stretch,u.transpose(0,2,1))
    H=x*x+v*v+2*C
    p2=(3*x*x-H)/2
    p3=-x*C-v*D+1.5*x*H-2.5*x**3
    p4=-(C*C+D*D)/2+3*x*(x*C+v*D)+3*H*H/8-15*x*x*H/4+35*x**4/8
    T=1-.8*x+.6*(y+p2)+.4*(p3-x*y)+.2*(p4+y*p2-t*t/2)
    re,im=1+x+C,v+D
    r2,G2=re*re+im*im,(1+y)**2-t*t
    r,G=np.sqrt(r2),np.sqrt(G2)
    euler=(2*(1+y)*y-2*t*t)/(G*r)-G*(re*(x+2*C)+im*(v+2*D))/r**3
    ph=G/r-.2*euler
    return u,T,ph

def features(m,z):
    u,T,P=phi_parts(m,z)
    delta=(T-P)/m.chord
    old=check.majorants(m.label,1)
    Q=monomials(m.stretch,u.transpose(0,2,1))
    cost=np.einsum('npd,pd->np',Q,old)/m.chord
    E=np.array([m.energy(x)[0] for x in z])
    W=z[:,:WEAK]
    A=np.linalg.norm(z,axis=1)
    pair=np.linalg.norm(u,axis=2)*2
    c=np.array([np.linalg.norm(m.energy(x)[1]) for x in z])
    force=np.array([m.energy(x)[1]@x for x in z])
    return np.column_stack((E,A,np.linalg.norm(W,axis=1),pair.max(1),c,force,E-.2*force,delta.sum(1),cost.sum(1)))

def data(l,k,quiet=False):
    m=model(l,k)
    t=time.time()
    z=initial(m,120)
    np.save(WORK/f"val{l}_{k}.npy",z)
    if quiet:return z
    rep=[]
    for x in z:
        if all(np.linalg.norm(x-y)>.025 for y in rep):
            rep.append(x)
    rep=np.array(rep)
    print("label",l,"modes",m.modes[:10],"n",len(rep),"time",time.time()-t)
    print("E, |z|, |w|, max pair norm, |g|, Euler, Phi, true Taylor err, old quartic cost")
    print(features(m,rep)[:40])
    print("Weak coordinates",rep[:10,:7])
    print("radii ranges",np.quantile(m.chord,[0,.25,.5,.75,1]))
    for x in rep[:5]:
        tau=(m.V@x).reshape(25,2)
        print("top tangents",np.sort(np.linalg.norm(tau,axis=1))[-6:])
        u,T,P=phi_parts(m,x[None,:])
        old=check.majorants(m.label,1)
        Q=monomials(m.stretch,u.transpose(0,2,1))
        cost=np.einsum('npd,pd->np',Q,old)/m.chord
        ix=np.argsort(-cost[0])[:5]
        print("top loss",np.column_stack((ix,m.chord[ix],cost[0,ix],(T-P)[0,ix]/m.chord[ix],np.linalg.norm(u[0,ix],axis=1)*2)))
    print(flush=True)
if __name__=="__main__":
    for l in map(int,sys.argv[1:]):
        data(l,620)
