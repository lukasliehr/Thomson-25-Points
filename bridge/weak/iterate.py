"""Generate adaptive whole-ball matrix proposals for one annulus, including both reflected readings."""
from bins import *
from sdp import Enhanced,model,polynomial
from wide.search.certificates import pointer
from scipy.cluster.vq import kmeans2
from scipy.spatial.distance import cdist
WID=610
SIGNS = {0: [-1,-1,-1,1,-1,1,1],1:[-1,-1,1,-1,1,-1,-1]}

def run(l,tag,steps,n,delta=0.25,hi=0.):
    st=time.time()
    rng=np.random.default_rng(550)
    m=model(l,WID)
    if hi:m.high=hi
    name=WORK/f'{l}_{tag}'
    name.mkdir(parents=True,exist_ok=True)
    alt=np.load(SEED/f'safe{l}_610.npy')
    pr=Enhanced(m,alt)
    rep=SEED/f'safereps{l}_610.npy'
    pts=[m.weak_points(rng,15000),m.weak_points(rng,7000,size=m.low),m.weak_points(rng,2500,size=.27)]
    if rep.exists():
        p=np.load(rep)[:,:7]
        pts += [p,p.repeat(15,axis=0)+rng.normal(size=(len(p)*15,7))*.014]
    extra=name/'extra.npy'
    if extra.exists():pts.append(np.load(extra))
    w=np.vstack(pts)
    w=w[np.linalg.norm(w,axis=1)<m.high]
    if l in SIGNS:
        w[w[:,0]<0]*=np.array(SIGNS[l])
    signs=np.array(SIGNS[l] if l in SIGNS else [1]*7)
    def both(state,w):
        return np.maximum(pr.values(state,w),pr.values(state,w*signs))
    def save(state,j):
        np.savez(name/f'q{j:04d}.npz',M=state[0],G=state[1],mu=state[2])
    def state(file):
        data=np.load(file)
        z=[data[k] for k in ('M','G','mu')]
        return z+[np.zeros_like(v) for v in z]
    def iterate(state,pts,step,iterations):
        cost=list(map(lambda x:np.ascontiguousarray(x,float),pr.cost(pts)))
        pr.lib.iterate(pr.handle,*map(pointer,state),pointer(pr.weak),len(pr.weak),*map(pointer,cost),ctypes.c_double(step),ctypes.c_double(3e-4),iterations,0)
    initial=[SEED/'statexsafe0_610_0.61_0.npz',SEED/'c0.npz'] if not l and not hi else []
    paths=initial+sorted(name.glob('q*.npz'))
    if len(paths):
        scores=np.array([both(state(path),w) for path in paths])
        best=np.max(scores,axis=0)
    else:
        best=np.full(len(w),-1.)
    print('start',l,tag,'high',m.high,'sample',len(w),'remaining',sum(best<0),'scores',np.quantile(best,[0,.01,.1,.25]),time.time()-st,flush=True)
    ix=len(paths)
    t0=ix
    failures=np.zeros(len(w))
    count=0
    while count<n:
        count+=1
        radius=delta*max(.15,.55**(count//17))
        if ix==0:case=w[:2000]
        elif ix==1:case=w[15000:18000]
        else:
            left=np.where((best<.001)&(failures<6))[0]
            if not len(left):break
            trial=rng.choice(left,min(100,len(left)),replace=False)
            scales=radius*.6**failures[trial]
            distances=cdist(w[trial],w[left])
            val=np.maximum(0,1-(distances/scales[:,None])**2)
            wt=1.5+np.minimum(.3,-25*best[left])
            pick=np.argmax((val@wt)/np.sqrt(.25+failures[trial]))
            ids=left[distances[pick]<=scales[pick]]
            if len(ids)>1000:ids=rng.choice(ids,1000,replace=False)
            case=w[ids]
            failures[ids]+=1
            if l in SIGNS and (count%2)==0:case=case*signs
        if ix<=1:
            raw=pr.start()
        else:
            if len(paths):
                p0=np.argmax(np.mean(scores[:,ids],axis=1))
                if count%3==0:p0=0 if np.linalg.norm(case.mean(0))>.41 else 1
                raw=state(paths[p0])
            else:raw=pr.start()
        s=pr.feasible(raw)
        d0=time.time()
        print('try',count,'targets',len(case),'mean',np.round(case.mean(0),3),'eig',round(s,6),'v0,avg',pr.values(raw,case).min(),pr.values(raw,case).mean(),flush=True)
        for k in range(0,(350 if ix<=1 else steps),50):
            iterate(raw,case,.2 if ix>1 else .7,50)
            v=pr.values(raw,case)
            if np.percentile(v,10)>.006 and k>0: break
        raw[2][:]=np.where(raw[2]<2e-4,0,raw[2])
        pr.lib.freeze(pr.handle,1)
        for fix in range(8):
            iterate(raw,case,.025,40)
            feas=pr.feasible(raw)
            if feas>1.3e-4:break
        pr.lib.freeze(pr.handle,0)
        v=pr.values(raw,case)
        sc=both(raw,w)
        print('cost',round(time.time()-d0,2),'n',k+50,40*(fix+1),'eig',round(feas,6),'v',np.round(np.quantile(v,[0,.1,.5,1]),5),'improves',sum((best<0)&(sc>0)),flush=True)
        if feas>3.e-5 and (ix<=1 or np.any((best<.001)&(sc>.001))):
            save(raw,ix)
            scores=np.vstack([scores,sc]) if len(paths) else sc[None,:]
            paths.append(name/f'q{ix:04d}.npz')
            ix+=1
            best=np.maximum(best,sc)
            print('remaining',sum(best<0),sum(best<.001),'min',best.min(), 'total time',round(time.time()-st,2),flush=True)
        if count%3==0:
            np.savez(name/'sample.npz',w=w,best=best,scores=scores)
    np.savez(name/'sample.npz',w=w,best=best,scores=scores)
if __name__=='__main__':
    run(int(sys.argv[1]),sys.argv[2],int(sys.argv[3]),int(sys.argv[4]),*map(float,sys.argv[5:]))
