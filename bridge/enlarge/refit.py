"""Refine approximate pair cuts, then probe the resulting comparison. Numerical discovery only."""
from game import *
from scipy.optimize import linprog
from concurrent.futures import ProcessPoolExecutor

def solve(job):
    p,b,r,lim,x0,ut,seed=job
    rng=np.random.default_rng(seed)
    least=(.5838/r*.99997)**2
    mask=np.array([0,2,3,4,5,11,13,14,16,12,15,17,18,19,20])
    def rows(u):
        rem,ratio=remainder(b,u)
        ok=ratio>=least
        d=(learn.SQ+(u[ok]*u[ok]).sum(1))**2
        return basis(u[ok])*(SCALE**4/d)[:,None],rem[ok]/d,u[ok]
    sample=lambda n:directions(rng,n)*rng.uniform(0.,lim,(n,1))
    u=np.vstack((sample(6000),learn.u_bounds(b,least,lim,rng,5000),ut,np.zeros((1,4))))
    A,f,u=rows(u)
    c=basis(ut).mean(0)+.03*basis(directions(rng,1500)*.09).mean(0)
    old=x0/SCALE**4
    x=old.copy()
    X,Y=[],[]
    guard=.04*min(1.,(1/r)**3)
    for it in range(13):
        gap=A@x-f
        ix=np.argpartition(gap,64)[:64]
        best=gap[ix]
        w=u[ix]
        for j in range(35):
            t=w+rng.normal(size=w.shape)*(.026*.78**j)
            t*=np.minimum(1,lim/np.linalg.norm(t,axis=1))[:,None]
            rem,ratio=remainder(b,t)
            h=(basis(t)@x*SCALE**4-rem)/(learn.SQ+(t*t).sum(1))**2
            keep=(ratio>=least)&(h<best)
            w[keep]=t[keep]
            best[keep]=h[keep]
        if best.min()>guard*.6:break
        new,lim0,_=rows(w)
        X.append(new);Y.append(lim0+guard)
        M=np.vstack(X)
        g=np.hstack(Y)-M@old
        res=linprog(c[mask],A_ub=-M[:,mask],b_ub=-g,bounds=(0,None),method="highs",options=dict(threads=1))
        if res.status: raise RuntimeError((p,res.message))
        x=old.copy();x[mask]+=res.x
    return x*SCALE**4,best.min(),it

def run(code,l=0,jobs=1):
    now=time.time()
    cap=620
    m,z=load(l,cap)
    g=np.load(WORK/f"game{code}.npz")
    alt,bad,score=g['alt'],g['bad'],g['score']
    u=pair_coords(m,np.vstack((z,bad[score.argsort()[:60]])))
    tasks=[(p,m.stretch[p],m.chord[p],m.high*.5001,alt[p],u[:,p],19+p) for p in range(300)]
    out=[]
    with ProcessPoolExecutor(jobs) as pool:
        for i,row in enumerate(pool.map(solve,tasks,chunksize=4)):
            out.append(row)
            if i%50==49: print(i+1,time.time()-now,flush=True)
    pars=np.array([x[0] for x in out])
    np.save(WORK/f"ref{code}.npy",pars)
