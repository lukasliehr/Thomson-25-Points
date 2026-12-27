"""Nonhomogeneous pair majorant search. Discovery only."""
import warnings
from scipy.optimize import OptimizeWarning
warnings.simplefilter('ignore',OptimizeWarning)
from fit import *
from concurrent.futures import ProcessPoolExecutor
SQ=.003
MARGIN=.015

def u_bounds(b,least,lim,rng,n):
    # Approximate intersection between sphere and separation cutoff; rough coverage suffices for discovery.
    s=directions(rng,n)*lim
    ok=remainder(b,s)[1]>=least
    good=s[ok]
    bad=s[~ok]
    if len(bad)==0:return good
    t0=np.zeros(len(bad));t1=np.ones(len(bad))
    for j in range(20):
        q=(t0+t1)*.5
        inside=remainder(b,bad*q[:,None])[1]>=least
        t0,t1=np.where(inside,q,t0),np.where(inside,t1,q)
    a=bad*t0[:,None]
    g=good[rng.integers(len(good),size=len(bad))]
    t0=np.zeros(len(bad));t1=np.ones(len(bad))
    def arc(q):
        s=g+(bad-g)*q[:,None]
        return s*(lim/np.linalg.norm(s,axis=1))[:,None]
    for j in range(20):
        q=(t0+t1)*.5
        inside=remainder(b,arc(q))[1]>=least
        t0,t1=np.where(inside,q,t0),np.where(inside,t1,q)
    return np.vstack((good,a,arc(t0)))

def learn(task):
    p,b,r,lim,t,spread,seed,flex=task
    least=(.5838/r*.999)**2
    rng=np.random.default_rng(seed)
    guard=MARGIN * min(1., (1./r)**3)
    def create(u):
        rem,ratio=remainder(b,u)
        ok=ratio>=least
        if flex:
            i,j=u[:,0]+1j*u[:,1],u[:,2]+1j*u[:,3]
            e=1+b*(j-i)+i*j
            a,q=abs(i)**2,abs(j)**2
            v=np.sqrt((1+a)*(1+q))/abs(e)
            rem+=flex*v*(a/(1+a)+q/(1+q)-np.real((b*(j-i)+2*i*j)/e))
        div=(SQ+(u*u).sum(1))**2
        return basis(u)[ok]*(SCALE**4/div[ok])[:,None],(rem[ok]/div[ok]+guard),u[ok]
    def interior(count):
        return directions(rng,count)*rng.uniform(0.,lim,(count,1))
    u=np.vstack((interior(3500),u_bounds(b,least,lim,rng,3500),t,np.zeros((1,4))))
    A,f,u=create(u)
    isotropic=directions(rng,3000)
    # max sampled radius in normalized units. A small global fourth moment penalizes exploding tails.
    if spread<0:
        acute=np.vstack((directions(rng,5000)*lim,u_bounds(b,least,lim,rng,5000)))
        good=remainder(b,acute)[1]>=least
        acute=acute[good]
        regular=np.vstack((.14*isotropic,.05*isotropic,acute))
        spread=-spread
    else:
        regular=np.vstack((.11*isotropic, .05*isotropic, np.zeros((2000,4))))
    c=basis(t).mean(0)+spread*basis(regular).mean(0)
    c/=abs(c).max()
    active=rng.choice(len(u),230,replace=False)
    for it in range(35):
        res=linprog(c,A_ub=-A[active],b_ub=-f[active],bounds=[(-3000.,3000.)]*len(c),method="highs",options=dict(threads=1))
        if res.status: raise RuntimeError((it,p,res.message))
        x=res.x
        gap=A@x-f
        worst=np.argpartition(gap,32)[:32]
        if gap[worst].min()<-2e-6:
            add=worst[gap[worst]<-1e-6]
            active=np.r_[active,add]
            continue
        if it>15:break
        sample=u[worst]
        eps=.015
        for rep in range(6):
            du=rng.normal(size=(len(sample),6,4))*eps
            z=(sample[:,None,:]+du).reshape(-1,4)
            z*=np.minimum(1,lim/np.linalg.norm(z,axis=1))[:,None]
            Al,fl,ul=create(np.vstack((z,sample)))
            gap2=Al@x-fl
            small=np.argpartition(gap2,16)[:16]
            sample=ul[small]
            eps*=.5
        add=np.nonzero(gap2<-guard*.1)[0]
        if not len(add): break
        A=np.vstack((A,Al[add])); f=np.r_[f,fl[add]]; u=np.vstack((u,ul[add]))
        active=np.r_[active,np.arange(len(A)-len(add),len(A))]
    return x*SCALE**4

def sample(m,z,seed=1):
    rng=np.random.default_rng(seed)
    points=[]
    for w in m.weak_points(rng,180):
        x=m.lowest(w,rng.normal(size=40)*.02)
        if np.linalg.norm(x)<m.high*1.04:
            points.append(x)
    return np.vstack((z,z,np.array(points)))
def train(l,cap,spread=.35,jobs=1,flex=0.):
    m,z=load(l,cap)
    now=time.time()
    t=pair_coords(m,sample(m,z))
    print("sample",t.shape,time.time()-now,flush=True)
    seed=567
    tasks=[(p,m.stretch[p],m.chord[p],m.high*.5001,t[:,p],spread,seed+p,flex) for p in range(300)]
    out=[]
    with ProcessPoolExecutor(jobs) as pool:
        for i,row in enumerate(pool.map(learn,tasks,chunksize=4)):
            out.append(row)
            if i%50==49: print(i+1,time.time()-now,flush=True)
    pars=np.array(out)
    np.save(WORK/f"lp{l}_{cap}_{spread}_{flex}.npy",pars)
    v=np.array([basis(t[:,p])@q/m.chord[p] for p,q in enumerate(pars)]).sum(0)
    print("penalty",np.quantile(v[:len(z)],[0,.1,.5,.9,1]),np.quantile(v[len(z)*2:],[0,.1,.5,.9,1]),"origin",np.sum(pars[:,0]/m.chord))
if __name__=="__main__":
    train(int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]),float(sys.argv[5]) if len(sys.argv)>5 else 0.)
