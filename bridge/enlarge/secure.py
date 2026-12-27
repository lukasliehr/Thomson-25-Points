"""Repair failed LP proposals and run the complete per-pair Taylor checks."""
from proof import *
from concurrent.futures import ThreadPoolExecutor
from scipy.optimize import minimize
from learn import SQ

def shift(q,delta):
    out=q.copy()
    out[0]-=delta*SQ**2
    out[2:6]-=delta*SQ
    out[[11,13,14,16]]-=delta*.25
    out[[12,15,17,18,19,20]]-=delta*.5
    return out

def worst(m,p,cap,coef,center):
    r,b=m.chord[p],m.stretch[p]
    least=(.5838/r*.99997)**2
    lim=.5*cap/1000*1.00002
    scale=SCALE**np.array([len(k) for k in KEYS])
    delta=taylor_coeff(m)[p]-coef*scale
    delta[0]+=1.
    def loss(x):
        a,b1,c,d=x
        u=np.array([[(c-a)/2,(d-b1)/2,(c+a)/2,(d+b1)/2]])
        rem,ratio=remainder(b,u)
        q=(u*u).sum()
        G=(basis(u)@delta-rem)/(SQ+q)**2
        return float(G[0]), np.array([ratio[0]-least,lim**2-q])
    result=minimize(lambda x:loss(x)[0],center,constraints=[dict(type='ineq',fun=lambda x:loss(x)[1])],
                    method='SLSQP',bounds=[(-lim*1.415,lim*1.415)]*4,options=dict(ftol=1.e-10,maxiter=80))
    val,con=loss(result.x)
    return min(loss(center)[0],val if con.min()>-1e-5 else 0)

def run(l,cap,code,jobs=2,compile_first=True):
    now=time.time()
    if compile_first:build()
    m,z=load(l,620)
    old=np.load(WORK/(code+'.npy'))
    table=direct(m,old)
    chart.separations(l)
    pair_cap=cap if l<2 else round(cap*469/490)
    def repair(p):
        q=table[p]
        delta=0.
        for j in range(16):
            line,v=one(l,p,pair_cap,q,1000000,True)
            status=line.split()[1]
            if status=='VERIFIED':
                return q,line,j,delta
            if len(v)!=4:raise RuntimeError((p,line,v))
            d=max(.003,min(3.,.01-1.08*worst(m,p,pair_cap,q,v)))
            delta+=d
            q=shift(q,d)
        raise RuntimeError((p,line,v))
    out=[]
    with ThreadPoolExecutor(jobs) as pool:
        for i,row in enumerate(pool.map(repair,range(300))):
            out.append(row)
            if i%20==19:print(i+1,time.time()-now,"adjusted",sum(x[2]>0 for x in out),flush=True)
    table=np.array([row[0] for row in out])
    np.save(WORK/f"direct{l}_{cap}.npy",table)
    (WORK/f"pair{l}_{cap}.log").write_text('\n'.join(f"{line} {j} {shift}" for q,line,j,shift in out)+'\n')
    print("verified",len(out),"boxes",sum(int(x[1].split()[2]) for x in out),"shift totals",np.round(np.quantile([x[3] for x in out],[0,.5,.75,.9,.99,1]),5),flush=True)
    pars=taylor_coeff(m)-table*SCALE**np.array([len(k) for k in KEYS])
    pars[:,0]+=1.
    np.save(WORK/f"safe{l}_{cap}.npy",pars)
    m=model(l,cap)
    reps=minima(m,z,pars)
    np.save(WORK/f"safereps{l}_{cap}.npy",reps)
