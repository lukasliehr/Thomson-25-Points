"""Rigorous alignment and projected derivative bounds on two slabs."""
from source import A,Mat,get,tube,geometry,kernel,dot,require
import numpy as np
from kernel import eye,positive,midmat,numeric,norm,vertices,pairs


def jets(P,T,R,D,axes,w,beta):
    H=R*R.transpose()
    g=[A(0) for _ in range(50)]
    E=A(0)
    for i,j in pairs:
        c=dot(P[i],P[j])
        v=1/(2-2*c).sqrt()
        E+=v
        ids=[2*i,2*i+1,2*j,2*j+1]
        l={a:dot(T[a],P[j if a//2==i else i]) for a in ids}
        for a in ids:
            g[a]+=v**3*l[a]
            for b in ids:
                h=-c*int(a==b) if a//2==b//2 else dot(T[a],T[b])
                H[a,b]+=v**3*h+3*v**5*l[a]*l[b]
    J=Mat(axes)*D
    require(len(w)==len(axes))
    require(sum((g[a]-sum(w[i]*J[i,a] for i in range(len(w))))**2 for a in range(50))<A('1e-20'))
    G=D.transpose()*D+R*R.transpose()
    H=A('.6')*H+beta*J.transpose()*J
    U=np.linalg.inv(np.linalg.cholesky(numeric(G)))
    values,B=np.linalg.eigh(U@numeric(H)@U.T)
    V=midmat((U.T@B)*1.000001)
    M=[A(float(x))-A('.000001') for x in values]
    h=V.transpose()*H*V
    for i in range(50):
        h[i,i]-=M[i]
    positive(h)
    positive(V.transpose()*G*V-eye(50))
    return E,V,M


def bound(P,T,V,e,direction):
    w=V.tolist()
    U=[Mat(T[2*i:2*i+2]).transpose()*Mat(w[2*i:2*i+2]) for i in vertices]
    S=[u.transpose()*u for u in U]
    raw=Mat(50,50)
    for k,(i,j) in enumerate(e):
        c=dot(P[i],P[j])
        M=U[i].transpose()*U[j]
        Q=(M+M.transpose()-c*(S[i]+S[j]))/2
        raw+=direction[k]*Q
    return raw


def run(label,detail=False):
    P,T,R,D,e,p,q,length,direction,w=get(label)
    radius=A('.081')
    fraction=A(label)/10
    beta=A('.027' if label==4 else '.036')
    require(0<w<A('.001'))
    offset=[dot(P[i],P[j])-p[k]-fraction*length*direction[k] for k,(i,j) in enumerate(e)]
    tol=A('.0000001')
    require(abs(dot(offset,direction))<tol)
    edge=A('.0586')
    require(radius**2+edge**2<A('.010'))
    require(A('.3')*length<=edge)
    half=length/10+tol
    require((radius+dot(offset,offset).sqrt())**2+half**2<A('.01'))
    print('Reference',label,'offset',dot(offset,offset).sqrt(),flush=True)
    geometry.stress(P,e)
    geometry.orientation(P,e)
    geometry.scalars()
    E,V,M=jets(P,T,R,D,[direction],[w],beta)
    tube.metric(P,T,D,V,False,e)
    K=tube.contract(False)
    Z=bound(P,T,V,e,direction)
    if detail: print("Z norm",np.linalg.norm(numeric(Z),2))
    norm(Z,'.34')
    d=A('1.94')*K
    t=half+A('.34')*K**2+A('.31')*d**3+A('.24')*d**4
    floor=E-A('.8')*(w*t+A('1e-10')*d)-beta*t*t/2
    print('Projected width',t,'energy floor after the quartic test',floor,flush=True)
    require(floor>A('243.812760299'))
    return P,T,V,M,K


if __name__=="__main__":
    for label in [4,6]:
        run(label,True)
