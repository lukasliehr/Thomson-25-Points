"""Use slack in the norm multipliers to reuse a Gram certificate in multiple smaller shells."""
from schur import *
def lift(sh,cert,M):
    # Schur complement over monomials with a stiff index except the linear ones.
    G=cert[1]*check.UNIT**2
    ix=np.r_[I,J[:40]]
    rest=np.r_[J[40:],L]
    ML=M[np.ix_(rest,ix)]
    S=M[np.ix_(ix,ix)]-ML.T@solve(M[np.ix_(rest,rest)],ML,assume_a='pos')
    m=np.zeros_like(S)
    indices=np.r_[1:8,36:76]
    m[np.ix_(indices,indices)]=G
    return S,m

def gain(sh,old,Q,d,k):
    S=Q+d*k
    return S[:36,:36]-S[:36,36:]@solve(S[36:,36:],S[36:,:36],assume_a='pos')

def sample(sh,n,write=True):
    model=Model(sh.l,1)
    rng=np.random.default_rng(42)
    a,N,b=model.planes[:,:7],model.planes[:,7:],model.offsets
    high,low=model.high,model.low
    w=np.concatenate([model.weak_points(rng,n),model.weak_points(rng,n//3,size=low)])
    reps=SEED/f'safereps{sh.l}_610.npy'
    if reps.exists():w=np.vstack((w,np.load(reps)[:,:7]))
    return w

def bins(label,cap,files,n=24000):
    sh,x0,p,M=load(label,cap,files[0])
    W0=sample(sh,n)
    high=float(sh.high)
    low=float(sh.low)
    print('sample',W0.shape,low,high)
    signs=np.array([-1,-1,-1,1,-1,1,1] if label==0 else [-1,-1,1,-1,1,-1,-1])
    ww=np.vstack([W0,W0*signs])
    w2=(W0*W0).sum(1)
    e=W(ww/sh.sigma[:7])
    initial=np.full(len(W0),-100.)
    arrays=[]
    for i,path in enumerate(files):
        if i:
            x0=gram.state(path)
            p=sh.prove(*x0);M=old.assemble(sh,*x0)
        S,m=lift(sh,x0,M)
        val=polvalue(p,ww/high)
        worst=np.maximum(*np.split(val,2))
        initial=np.maximum(initial,worst)
        print(path.name,'mu',x0[2],'lam',len(x0[-1]),'uncovered',sum(initial<=0),'worst',np.quantile(initial,[0,.005,.01,.025,.05,.1,.25]),flush=True)
        arrays.append((S,m,val,x0[2]))
    for count in (1,2,4,8,16,32):
        top=np.full(len(W0),100.)
        allg=[]
        for a,b in zip(np.linspace(low,high,count+1),np.linspace(low,high,count+1)[1:]):
            best=np.full(len(W0),-100.)
            for S,m,vals,mu in arrays:
                G=gain(sh,None,S,m,1.-(b/high)**2)
                score=vals+mu*(a*a-low*low)+np.sum((e@G)*e,axis=1)
                best=np.maximum(best,np.maximum(*np.split(score,2)))
            best[w2>b*b]=100
            allg.append(best)
            top=np.minimum(top,best)
        print(count,'failed',sum(top<0),'range',np.round(np.quantile(top,[0,.005,.01,.025,.05,.10,.25]),4),'each',np.sum(np.array(allg)<0,axis=1))
        if count==8:
            print('by weak norm',[int(sum((top<0)&(w2>=a*a)&(w2<b*b))) for a,b in zip(np.arange(.1,.61,.05),np.arange(.15,.66,.05))])
            np.savez(WORK/f'diag{label}.npz',w=W0,worst=top,values=np.array(allg))
if __name__=='__main__':
    bins(0,610,[SEED/'statexsafe0_610_0.61_0.npz', SEED/'c0.npz'],11000)
