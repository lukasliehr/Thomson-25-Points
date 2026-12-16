"""Optional station search. Nothing here is trusted by the verifier."""
from pathlib import Path
from plane import plane,MATCH,read
import numpy as np


def solve(x,edge,axes,target):
    i,j = edge.T
    weights = np.zeros(len(target))
    for _ in range(10):
        frame = np.empty((25,3,2))
        frame[:,0,:] = -x[:,1:]
        frame[:,1:,:] = np.eye(2)[None]-x[:,1:,None]*x[:,None,1:]/(1+x[:,:1,None])
        R = np.cross(x[:,None],frame.transpose(0,2,1)).reshape(50,3)
        v = x[:,None]-x[None,:]
        d2 = (v*v).sum(axis=2)
        np.fill_diagonal(d2,np.inf)
        h = d2**-.5
        a = h**3
        a[i,j] -= weights@axes
        a[j,i] -= weights@axes
        g = -np.einsum('ijk,ij->ik',v,a)
        W = np.einsum('ijk,ijl,ij->ijkl',v,v,3*h**5)-a[:,:,None,None]*np.eye(3)[None,None]
        H = -W
        H[np.arange(25),np.arange(25)] = W.sum(axis=1)-np.sum(g*x,axis=1)[:,None,None]*np.eye(3)[None]
        H2 = np.einsum('ika,ijkl,jlb->iajb',frame,H,frame).reshape(50,50)+R@R.T
        G = np.einsum('ika,ik->ia',frame,g).ravel()
        D = np.zeros((69,50))
        for k,(u,v) in enumerate(edge):
            D[k,2*u:2*u+2]=x[v]@frame[u]
            D[k,2*v:2*v+2]=x[u]@frame[v]
        J = axes@D
        residual = axes@(x@x.T)[i,j]-target
        M = np.block([[H2,-J.T],[-J,np.zeros((len(weights),len(weights)))]])
        change = np.linalg.solve(M,np.r_[G,-residual])
        weights -= change[50:]
        x -= np.einsum('ijk,ik->ij',frame,change[:50].reshape(25,2))
        x /= np.linalg.norm(x,axis=1)[:,None]
    return x,weights


if __name__=="__main__":
    P,Q,R=[np.array(read(n)[0],float) for n in (0,1,429)]
    R=R[np.argsort([ord(x)-97 for x in MATCH])]
    for y in (Q,R):
        u,_,v=np.linalg.svd(y.T@P)
        y[:]=y@u@v
    edges,p,axes,L,u,v=plane()
    axes=np.array(axes,float)
    proj=axes@np.array(p,float)
    coordinates=np.array([[float(L),float(u)],[0,float(v)]])
    targets=[(-.015,.100),(.046,.098),(.110,.085),(-.012,.154),(.064,.151),(.010,.205)]
    trials=[('4',[.4*float(L)]),('6',[.6*float(L)])]+[(f'two{i}',r) for i,r in enumerate(targets)]
    for name,r in trials:
        n=len(r)
        a,b=np.linalg.solve(coordinates,np.r_[r,0] if n==1 else r)
        X=(1-a-b)*P+a*Q+b*R
        X/=np.linalg.norm(X,axis=1)[:,None]
        X,w=solve(X,np.array(edges),axes[:n],proj[:n]+r)
        rows=(Path(__file__).parent/f'{name}.txt').read_text().splitlines()
        old=np.array([list(map(int,row.split())) for row in rows[1:]],dtype=float)/1e14
        print(name,'stereographic deviation',np.max(abs(X[:,1:]/(1+X[:,:1])-old)),'weights',w)
