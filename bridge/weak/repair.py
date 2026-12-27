"""Numerical Gram lift repair by two additional nonnegative sphere multipliers."""
from bins import *
from sdp import Enhanced,model,polynomial,UNIT,H0,H1,IU,JU
from wide.search.certificates import pointer
from scipy.linalg import eigvalsh
from copy import copy
from softplus.proof import A,eye
from bridge.enlarge import symmetry

STIFF=np.setdiff1d(np.arange(T),I)
def tilted(sh,nu,hi):
    new=copy(sh)
    R=A(int(hi))/1000
    new.energy=sh.energy-A(float(nu))*R**2
    new.hessian=sh.hessian+eye(47)*(A(float(nu))/A('.3'))
    new.d=np.array([check.down((A(float(v))/R)**2) for v in sh.sigma])
    return new

def lift(pro,st,f=.58,margin=3.e-5):
    M,G,mu=st[:3]
    # Use the same multipliers as the full checker.
    mu[mu<2e-6]=0
    pro.lib.freeze(pro.handle,1)
    pro.lib.affine(pro.handle,*map(pointer,(M,G,mu)))
    pro.lib.freeze(pro.handle,0)
    sig=pro.sigma
    x=sig**2/(UNIT**2)
    d=np.r_[0.,(1.-f)*x/(H1**2),f*x[IU]*sig[JU]**2/(pro.model.high**2)]
    y=1/np.sqrt(d[STIFF])
    C=M[np.ix_(STIFF,STIFF)]
    e=eigvalsh((C-margin*np.eye(len(C)))*np.outer(y,y),subset_by_index=[0,0])[0]
    z=1/np.sqrt(f*x)
    g=np.linalg.eigvalsh((G-margin*.2*np.eye(47))*np.outer(z,z))[0]
    nu=max(0.,2.e-8-e,2.e-8-g)
    if nu>.12:return None
    M.flat[::T+1]+=nu*d
    G.flat[::48]+=nu*f*x
    B=M[np.ix_(STIFF,I)]
    C=M[np.ix_(STIFF,STIFF)]-margin*np.eye(len(C))
    H=B.T@solve(C,B,assume_a='pos')
    M[np.ix_(I,I)]=(H+H.T)*.5+margin*np.eye(len(H))
    return nu

def cert(st):
    M,G,m=st[:3]
    return (M,G,float(m[-1]),[(i,float(v)) for i,v in enumerate(m[:-1]) if v>0])

def score(pro,st,w,nu):
    return pro.values(st,w)+nu*((w*w).sum(1)-pro.model.high**2)

def trial(label,cap,code):
    start=time.time()
    m=model(label,cap)
    path=SEED/f'safe{label}_610.npy'
    pro=Enhanced(m,np.load(path))
    sh=gram.Shell(label,ctypes.CDLL(str(SEED/'general.so')),np.load(SEED/f'direct{label}_610.npy'))
    x=np.load(SEED/'statexsafe0_610_0.61_0.npz')
    st=[x[k] for k in ('M','G','mu')]
    st+=[np.zeros_like(v) for v in st]
    samp=np.load(WORK/'0_test/sample.npz')
    w,vs=samp['w'],samp['best']
    focus=[.193,.213,-.195,.175,-.031,.165,.065] if not code else [.192,.179,-.14,.327,-.007,.159,.002]
    mask=(np.linalg.norm(w-focus,axis=1)<.27)&(vs<.001)
    targets=w[mask]
    cost=list(map(lambda a:np.ascontiguousarray(a,float),pro.cost(targets)))
    print('trial',len(targets),time.time()-start,'s',pro.values(st,targets).mean(),flush=True)
    for k in range(10):
        pro.lib.iterate(pro.handle,*map(pointer,st),pointer(pro.weak),len(pro.weak),*map(pointer,cost),ctypes.c_double(.08),ctypes.c_double(3e-4),32,0)
        x=[v.copy() for v in st[:3]]
        nu=lift(pro,x)
        if nu is None:
            print('not positive',k,flush=True)
            continue
        v=score(pro,x,targets,nu)
        exact=tilted(sh,nu,cap)
        co=exact.prove(*cert(x))
        val=polvalue(co,targets/cap*1000)
        print(k,time.time()-start,'nu',nu,'values',np.quantile(v,[0,.1,.5,1]),'pass',sum(v>0),'err',abs(v-val).max(),flush=True)
if __name__=='__main__':trial(0,610,int(sys.argv[1]))
