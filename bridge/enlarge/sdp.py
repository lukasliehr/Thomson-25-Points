"""Numerical Gram discovery for arbitrary pair quartics in the invariant basis."""
from diagnose import *
import ctypes
from wide.search.certificates import Problem, library, pointer, EXPLICIT, N, K, T, UNIT, H0, H1, IU, JU

def assemble(m,coeff,sigma):
    # Return coefficients in scaled variables y=z/sigma, normalized by UNIT^2.
    f=forms(m)*sigma
    a,b,u,v=f
    c=coeff.T/UNIT**2
    g=c[1]@a
    B=sum((f[k].T*c[k+2])@f[k] for k in range(4))
    dm=np.where(IU==JU,1.,np.sqrt(2.))
    pair=lambda p,q: ((p[:,IU]*q[:,JU]+p[:,JU]*q[:,IU])*dm/2.)
    X,Y,U,V,XY,UV=pair(a,a),pair(b,b),pair(u,u),pair(v,v),pair(a,b),pair(u,v)
    C=sum((p.T*c[k+6])@q for k,(p,q) in enumerate(((a,X),(a,Y),(a,U),(a,V),(b,UV))))
    q=lambda n:c[n,:,None]
    R=np.vstack((X,Y,U,V,XY)); S=np.vstack((q(11)*X+q(12)*Y+q(17)*U+q(18)*V,q(13)*Y+q(19)*U+q(20)*V,q(14)*U+q(15)*V,q(16)*V,q(21)*UV))
    Q=R.T@S
    return g,B,C,.5*(Q+Q.T)

class Enhanced(Problem):
    def __init__(self,m,alt):
        self.model=m
        h=2*np.maximum(.3*np.diag(m.H),.3)
        h[:WEAK]=1.6
        s=self.sigma=np.round(UNIT*h**-.25,12)
        coeff=coeffs(m,alt)
        self.con=(m.reference+coeff[:,0].sum())/UNIT**2
        self.lin,self.B,self.C,self.Q=assemble(m,coeff,s)
        self.d,self.c,self.low=s**2/m.high**2,s**2/UNIT**2,m.low
        planes=m.planes
        self.weak_lines,self.normal=planes[:,:WEAK],np.ascontiguousarray(planes[:,WEAK:]*s[WEAK:]).T/UNIT**2
        self.offsets,J=m.offsets,len(planes)
        quad,d,late=H1**4+2*H0**2,self.d,np.arange(N)>=WEAK
        near=np.outer(~late,~late)
        full=(d@d+2*d[:,None]**2+2*d[None,:]**2)/6
        weights=1+np.where(near,(d[WEAK:]@d[WEAK:])/6,full+1/quad)
        D=np.diag(np.diag(weights))+np.outer(d,d)/6
        D[:WEAK,:WEAK]-=np.outer(d[:WEAK],d[:WEAK])/6
        c=np.where(late,self.c,0)
        E=np.block([[D,c[:,None]/quad],[c[None,:]/quad,np.array([[1+c@c/quad]])]])
        line=np.linalg.inv(.5*self.normal.T@self.normal/(H0*H1)**2+np.eye(J))
        arrays=[self.B,self.C,self.Q,self.lin,self.normal,d,self.c,np.linalg.inv(E),np.linalg.inv(D),line,1/weights]
        self.kept,self.lib=[np.ascontiguousarray(a,float) for a in arrays],library(WORK)
        self.handle=ctypes.c_void_p(self.lib.create(*map(pointer,self.kept), J,WEAK,ctypes.c_double(H0),ctypes.c_double(H1)))
        self.weak=EXPLICIT.astype(np.int32)
    def values(self,state,w):
        return super().values(state,w)+(w/self.sigma[:WEAK])@self.lin[:WEAK]*UNIT**2
    def trial(self,z):
        y=z/self.sigma
        e=y[IU]*y[JU]*check.DM
        return UNIT**2*(self.con+self.lin@y+y@self.B@y+y@self.C@e+e@self.Q@e)


def loss_from_table(m, table):
    """Floating loss versus the original Taylor polynomial. For numerical optimization only."""
    data = taylor_coeff(m) - table * SCALE**np.array([len(k) for k in KEYS])
    data[:, 0] += 1.
    return data


def prepare(labels):
    """Recreate numerical search inputs directly from the shipped tables."""
    from bridge.enlarge.verify import table
    for label in labels:
        m = model(label, 610)
        loss = loss_from_table(m, table(label))
        path = WORK / f"safe{label}_610.npy"
        np.save(path, loss)
        print(path, flush=True)


def run(l,cap,code,steps,seed,high=.62):
    start=time.time()
    m,z=load(l,cap)
    if high != .62:
        m=model(l,round(1000*high))
    if code.startswith('g'):
        alt=np.load(WORK/f"game{code[1:]}.npz")['alt']
    elif code.startswith('x'):
        alt=np.load(WORK/(code[1:]+".npy"))
    else:
        alt=read(l,cap,code)
    p=polynomial(m,alt)
    problem=Enhanced(m,alt)
    rng=np.random.default_rng(seed)
    W=m.weak_points(rng,1500)
    W=np.vstack((W,z[:100,:7]))
    print("assembled",time.time()-start,"check",np.max(np.abs([problem.trial(x)-p.energy(x)[0] for x in z[:30]])),flush=True)
    state=problem.start()
    target=W if seed==0 else W[-seed:-seed+4 if seed>4 else None]
    cost=problem.cost(target)
    for it in range(steps):
        problem.iterate(state,cost,50,complete=False)
        v=problem.values(state,W)
        eig=np.linalg.eigvalsh(state[0])
        print(it*50+50,"time",round(time.time()-start,1),"feas",round(eig[0],6),"negative",(eig<0).sum(),"G",round(np.linalg.eigvalsh(state[1])[0],6),"covered",round(np.mean(v>0),4),"target",round(problem.values(state,target).mean(),5),"q",np.round(np.quantile(v,[0,.1,.5,.9,1]),5),flush=True)
    state[2][:]=np.where(state[2]<2e-4,0,state[2])
    problem.lib.freeze(problem.handle,1)
    problem.iterate(state,cost,50)
    print("end",problem.feasible(state),flush=True)
    np.savez(WORK/f"state{code}_{high}_{seed}.npz",M=state[0],G=state[1],mu=state[2])
if __name__=="__main__":
    if sys.argv[1:] and sys.argv[1] == "--prepare":
        prepare(list(map(int, sys.argv[2:])) or chart.LABELS)
    else:
        run(0,620,sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]) if len(sys.argv)>4 else .62)
