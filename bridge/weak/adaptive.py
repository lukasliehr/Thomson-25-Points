"""Generate compact Gram witnesses adaptively. Discovery only."""
from repair import *
from wide.search.certificates import encode as pack
from wide.check import decode as unpack
from scipy.spatial.distance import cdist
from scipy.optimize import minimize
import argparse

def rotations(l):
    if l!=6066:
        return [np.eye(7),np.diag(symmetry.SIGNS[l])]
    return [np.eye(7)]+[np.asarray(symmetry._weak(k).tolist(),float) for k in (1,-1)]


def adjusted(pro,st,target,margin=3e-5,frac=.6):
    X,G,m=st[:3]
    m[m<1e-5]=0
    pro.lib.freeze(pro.handle,1)
    pro.lib.affine(pro.handle,*map(pointer,(X,G,m)))
    pro.lib.freeze(pro.handle,0)
    sig=pro.sigma
    x=sig**2/UNIT**2
    R=pro.model.high
    d=np.r_[0.,(1.-frac)*x/H1**2,frac*x[IU]*sig[JU]**2/R**2]
    inv=1/np.sqrt(d[STIFF])
    C=X[np.ix_(STIFF,STIFF)]
    e,V=np.linalg.eigh((C-margin*np.eye(len(C)))*np.outer(inv,inv))
    g=np.linalg.eigvalsh((G-.2*margin*np.eye(47))/np.sqrt(frac**2*np.outer(x,x)))[0]
    B=V.T@(inv[:,None]*X[np.ix_(STIFF,I)])
    Z=pro.monomials(target)[-1]
    weight=(B@(Z.T@Z/len(Z))*B).sum(1)*UNIT**2
    lo=max(0.,2.e-6-e[0],2.e-6-g)
    if lo>.10:return
    hi=max(lo,.10)
    r2=np.mean(np.sum(target*target,axis=1))
    for _ in range(22):
        mid=(lo+hi)*.5
        gain=np.sum(weight/(e+mid)**2)
        if gain>(R**2 if mid>m[-1] else pro.low**2):lo=mid
        else:hi=mid
    nu=hi
    rem=max(0.,nu-m[-1])
    m[-1]=max(0.,m[-1]-nu)
    X.flat[::T+1]+=nu*d
    G.flat[::48]+=nu*frac*x
    A=(B.T/(e+nu))@B
    X[np.ix_(I,I)]=(A+A.T)*.5+margin*np.eye(36)
    return rem


def scores(p,w,hi):
    return polvalue(p,w/hi)


def make_shell(l,cap):
    gram.windows(610)
    sh=gram.Shell(l,ctypes.CDLL(str(SEED/'general.so')),np.load(SEED/f'direct{l}_610.npy'))
    sh.high=A(cap)/1000
    if 'N25_LOW' in os.environ:
        sh.low=A(int(os.environ['N25_LOW']))/1000
    sh.d=np.array([check.down((A(float(v))/sh.high)**2) for v in sh.sigma])
    return sh


def prove(sh,cap,st,nu):
    spec=cert(st)
    symmetry.check_weights(*spec[2:])
    return tilted(sh,nu,cap).prove(*spec)


def step(pro,st,cost,rate,n,margin=3.e-4):
    pro.lib.iterate(pro.handle,*map(pointer,st),pointer(pro.weak),len(pro.weak),*map(pointer,cost),ctypes.c_double(rate),ctypes.c_double(margin),n,0)


def loadfile(path):
    d=np.load(path)
    st=[d[k] for k in ('M','G','mu')]
    return st+[np.zeros_like(v) for v in st],float(d['nu']) if 'nu' in d else 0.


def run(l,cap,tag,n,base='./work/weak',seed=23):
    start=time.time()
    dest=Path(base)/f'{l}_{tag}'
    dest.mkdir(parents=True,exist_ok=True)
    m=model(l,610)
    m.high=cap/1000
    if 'N25_LOW' in os.environ:
        m.low=int(os.environ['N25_LOW'])/1000
    pro=Enhanced(m,np.load(SEED/f'safe{l}_610.npy'))
    sh=make_shell(l,cap)
    rng=np.random.default_rng(seed)
    signs=rotations(l)
    rep=np.load(SEED/f'safereps{l}_610.npy')[:,:7]
    TST=dest/'extra.npy'
    pts=[m.weak_points(rng,14000),m.weak_points(rng,4000,size=m.low),m.weak_points(rng,1000,size=.27),rep]
    explicit=TST.exists()
    if explicit: pts.append(np.load(TST))
    w=np.concatenate(pts)
    w*=np.minimum(1,m.high/np.linalg.norm(w,axis=1))[:,None]
    for r in signs[1:]:
        rr=(w@r.T)
        take=rr[:,0]>w[:,0]
        w[take]=rr[take]
    multi=np.vstack([w@r.T for r in signs])
    N=len(w)
    def score(p):
        return scores(p,multi,m.high).reshape(-1,N)
    paths=sorted(dest.glob('q*.npz'))
    values=[]
    for path in paths:
        st,nu=loadfile(path)
        p=prove(sh,cap,st,nu)
        values.append(score(p))
    best=np.max(np.stack(values),axis=(0,1)) if values else np.full(N,-1.)
    focus=np.ones(len(w),bool)
    goal=np.full(len(w),.0008)
    if explicit:goal[-len(pts[-1]):]=.002
    print(l,cap,'init',len(paths),N,sum(best<=0),sum(best<goal),round(best.min(),5),'time',time.time()-start,flush=True)
    failures=np.zeros(N)
    for it in range(n):
        ix=len(paths)
        left=np.nonzero((best<goal)&(failures<6))[0]
        if len(left)==0:break
        if ix<=1:
            raw=pro.start()
            target=w[:2000] if ix==0 else w[14000:17000]
            kmax=300
        else:
            samples=rng.choice(left,min(100,len(left)),replace=False)
            scales=np.minimum(.23,.05+.25*len(left)**.3/6)*.57**failures[samples]
            distances=cdist(w[samples],w[left])
            val=np.maximum(0,1-(distances/scales[:,None])**2)
            wt=1.5+np.minimum(.3,-25*best[left])
            pick=np.argmax((val@wt)/np.sqrt(.25+failures[samples]))
            ids=left[distances[pick]<=scales[pick]]
            if len(ids)>1000:ids=rng.choice(ids,1000,replace=False)
            failures[ids]+=1
            az=np.stack([a[:,ids].mean(1) for a in values])
            n0,side=np.unravel_index(az.argmax(),az.shape)
            if it%3==2:
                side=(side+1)%len(signs)
                n0=az[:,side].argmax()
            target=w[ids]@signs[side].T
            raw=loadfile(paths[n0])[0]
            raw[0]=raw[0].copy()
            kmax=360
        if len(target)<100:
            target=(target[:,None,:]+rng.normal(size=(len(target),6,7))*.007).reshape(-1,7)
        cost=list(map(lambda a:np.ascontiguousarray(a,float),pro.cost(target)))
        t0=time.time();top=None
        for k in range(0,kmax,60):
            step(pro,raw,cost,.45 if ix<2 else .16,60,4.e-4)
            if k<60:continue
            should=np.quantile(pro.values(raw,target),.25)
            if k<180 and should<.004:continue
            if ix>=2 and k<240 and it%3==0:continue
            trial=[v.copy() for v in raw[:3]]
            nu=adjusted(pro,trial,target)
            if nu is None:continue
            v=score_target=pro.values(trial,target)+nu*((target*target).sum(1)-m.high**2)
            merit=np.mean(np.minimum(v,.004))
            if top is None or merit>top[0]:top=(merit,trial,nu,k,0)
            if np.quantile(v,.1)>.003:break
        if top is None or top[0]<.001:
            raw[2][:]=np.where(raw[2]<2.e-5,0.,raw[2])
            for refine in range(3):
                pro.lib.freeze(pro.handle,1)
                step(pro,raw,cost,.01,45,4.e-4)
                pro.lib.freeze(pro.handle,0)
                trial=[v.copy() for v in raw[:3]]
                nu=adjusted(pro,trial,target)
                if nu is None:continue
                v=pro.values(trial,target)+nu*((target*target).sum(1)-m.high**2)
                merit=np.mean(np.minimum(v,.004))
                if top is None or merit>top[0]:top=(merit,trial,nu,k,refine+1)
                if np.quantile(v,.1)>.002:break
        if top is None:
            print(it,'no PSD',len(target),round(time.time()-t0,1),flush=True)
            continue
        merit,trial,nu,iterations,fix=top
        try:p=prove(sh,cap,trial,nu)
        except Exception as e:
            print('not verified',repr(e),flush=True);continue
        val=score(p)
        good=val.max(0)
        improves=(good>goal)&(best<=goal)
        gain=sum((best<0)&(good>0))
        print(it,'targets',len(target),'steps',iterations+60,fix,'merit',round(merit,6),'nu',round(nu,6),'scope',gain,sum(improves),'time',round(time.time()-t0,1),flush=True)
        if ix<2 or gain or improves.any():
            path=dest/f'q{ix:04d}.npz'
            np.savez(path,M=trial[0],G=trial[1],mu=trial[2],nu=nu)
            values.append(val);paths.append(path)
            best=np.maximum(best,good)
            print('saved',ix,'remaining',sum(best<0),sum(best<goal),'min',round(best.min(),5),'elapsed',round(time.time()-start,2),flush=True)
            np.savez(dest/'sample.npz',w=w,best=best)
    print('FINISH',len(paths),sum(best<0),sum(best<goal),flush=True)

if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],int(sys.argv[4]))
