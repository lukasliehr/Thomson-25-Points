"""Generate the rational center with mpmath. Discovery only."""
import mpmath as mp
import numpy as np
from pathlib import Path

HERE = Path(__file__).resolve().parent

fixed=[2,8,13,15,23]
pairs=[(22,0),(18,1),(3,16),(4,9),(5,12),(7,6),(24,10),(11,21),(14,19),(20,17)]
def center(a):
    s=[(0,0)]*25
    for i,x in zip(fixed[1:],a[:4]):
        s[i]=(x,mp.mpf(0))
    for (i,j),x,y in zip(pairs,a[4::2],a[5::2]):
        s[i],s[j]=(x,y),(x,-y)
    return s
def embed(a):
    p=[];t=[]
    for u,v in center(a):
        h=mp.mpf(2)/(1+u*u+v*v)
        p.append((h-1,u*h,v*h))
        t.append(((-u*h,1-u*u*h,-u*v*h),(-v*h,-u*v*h,1-v*v*h)))
    return p,t
def grad(*a):
    p,t=embed(a)
    out=[]
    for i in fixed[1:]+[i for i,j in pairs]:
        x=p[i]
        g=[mp.mpf(0) for _ in range(3)]
        for j,y in enumerate(p):
            if i==j: continue
            r3=(2-2*sum(u*v for u,v in zip(x,y)))**mp.mpf('-1.5')
            for k in range(3): g[k]+=r3*y[k]
        out.extend(sum(u*v for u,v in zip(t[i][k],g)) for k in range(1 if i in fixed else 2))
    return out


def orient(x):
    # Five fixed vertices and the ten pairs are specific to candidate.txt.
    a=x[2]
    c=np.linalg.svd(x[fixed])[2][-1]
    if c@x[22] < 0:
        c=-c
    b=np.cross(c,a)
    b/=np.linalg.norm(b)
    return x@np.column_stack((a,b,np.cross(a,b)))


def modes(x):
    n=len(x)
    d=x[:,None,:]-x[None,:,:]
    d2=np.sum(d*d,axis=2)
    np.fill_diagonal(d2,np.inf)
    h=d2**-0.5
    g=-np.einsum("ijk,ij->ik",d,h**3)
    T=np.zeros((n,3,2))
    T[:,1:, :]=np.eye(2)[None]-np.einsum('ij,ik->ijk',x[:,1:],x[:,1:])/(1+x[:,:1,None])
    T[:,0,:]=-x[:,1:]
    R=np.cross(x[:,None],T.transpose(0,2,1)).reshape(2*n,3)
    W=np.einsum('ijk,ijl,ij->ijkl',d,d,3*h**5)-(h**3)[:,:,None,None]*np.eye(3)[None,None]
    H=-W
    H[np.arange(n),np.arange(n)]=W.sum(axis=1)-np.sum(g*x,axis=1)[:,None,None]*np.eye(3)[None]
    H2=np.einsum('ika,ijkl,jlb->iajb',T,H,T).reshape(2*n,2*n)
    _,V=np.linalg.eigh(H2+R@R.T)
    V=V[:,:2]*[1 if V[0,0]>0 else -1, -1 if V[0,1]>0 else 1]
    B=np.rint(V*1e13).astype(np.int64).reshape(n,2,2)
    for i,j in pairs:
        i,j=sorted((i,j))
        B[j]=B[i]*np.array([-1,1])[:,None]
    B[fixed,0]=0
    return B.reshape(2*n,2)


if __name__=='__main__':
    mp.mp.dps=95
    X=orient(np.loadtxt(HERE/'candidate.txt'))
    x0=X[:,1:]/(1+X[:,:1])
    start=np.r_[x0[fixed[1:],0],x0[[i for i,j in pairs]].ravel()]
    root=mp.findroot(grad,tuple(start))
    digits=60
    D=10**digits
    uv=[f'{int(mp.nint(u*D))} {int(mp.nint(v*D))}' for u,v in center(root)]
    data=[str(digits),*uv]
    print('Reproduces center.txt', data==(HERE.parent/'center.txt').read_text().splitlines())
    p,t=embed(root)
    E=sum((2-2*sum(u*v for u,v in zip(x,y)))**mp.mpf('-.5') for i,x in enumerate(p) for y in p[i+1:])
    print('Numerical energy', E)
    print('Largest gradient component in symmetric reduction', max(map(abs,grad(*root))))
    B=modes(np.array(p,dtype=float))
    ref=np.loadtxt(HERE.parent/'modes.txt',dtype=np.int64)
    print('Maximum integer rounding difference in modes.txt',np.max(abs(B-ref)))
