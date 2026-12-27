"""Experimental cutting-plane exchange for lower bounds, focusing on concentration."""
from diagnose import *
import learn
from scipy.optimize._highspy._core import _Highs
from run import I,J

class Pair:
    def __init__(self,m,p,rng):
        b,r=m.stretch[p],m.chord[p]
        lim,least=.5001*m.high,(.5838/r*.999)**2
        u=np.vstack((directions(rng,1500)*rng.uniform(0.,lim,(1500,1)),learn.u_bounds(b,least,lim,rng,2500),np.zeros((1,4))))
        rem,ratio=remainder(b,u)
        ok=ratio>=least
        d=(learn.SQ+(u[ok]*u[ok]).sum(1))**2
        self.M=basis(u[ok])*(SCALE**4/d)[:,None]
        self.f=rem[ok]/d+learn.MARGIN*min(1.,(1./r)**3)
        self.s=_Highs()
        self.s.setOptionValue("output_flag",False)
        self.s.setOptionValue("threads",1)
        self.s.setOptionValue("presolve","off")
        self.v=np.arange(22,dtype=np.int32)
        self.s.addVars(22,np.full(22,-90.),np.full(22,90.))
        self.rows(rng.choice(len(d),140,replace=False))
    def rows(self,ix):
        n=len(ix)
        self.s.addRows(n,self.f[ix],np.full(n,np.inf),22*n,np.arange(n,dtype=np.int32)*22,np.tile(self.v,n),np.ascontiguousarray(self.M[ix]).ravel())
    def solve(self,c):
        self.s.changeColsCost(22,self.v,c/np.max(abs(c)))
        for k in range(50):
            self.s.run()
            if "Optimal" not in str(self.s.getModelStatus()):
                self.s.clearSolver()
                self.s.run()
                if "Optimal" not in str(self.s.getModelStatus()):raise RuntimeError(self.s.getModelStatus())
            x=np.array(self.s.getSolution().col_value)
            gap=self.M@x-self.f
            if gap.min()>-5e-6:return x*SCALE**4
            ix=np.argpartition(gap,12)[:12]
            self.rows(ix[gap[ix]<-1e-6])
        raise RuntimeError("no convergence")

def scores(p,z):
    return np.array([p.energy(x)[0] for x in z])

def moments(m,P,z,wt=None):
    u=pair_coords(m,z)
    q=basis(u[:,P].reshape(-1,4)).reshape(len(z),len(P),22)
    if wt is None:return q.mean(0)
    return np.einsum('npd,n->pd',q,wt)

def penalize(m,p,coef,floor):
    out=copy.copy(p)
    def energy(x):
        val,g=p.energy(x)
        t=(m.V@x).reshape(25,2)
        s=(t*t).sum(1)
        return val+coef*(floor-s@s),g-4*coef*(m.V.T@(s[:,None]*t).ravel())
    out.energy=energy
    return out

def projected_descent(m,x):
    def f(z):
        scale=min(1.,m.high/max(1e-10,np.linalg.norm(z)))
        z=z*scale
        v,g=m.penalized(z,60.)
        if scale<1.:
            g=scale*(g-z*((z@g)/(z@z)))
        return v,g
    r=minimize(f,x,jac=True,method="L-BFGS-B",options=dict(maxiter=45,ftol=1.e-10)).x
    return r*min(1.,m.high/np.linalg.norm(r))

def starts(m,rng,N):
    x=rng.normal(size=(N,47))/np.sqrt(np.maximum(m.modes,.9))
    x*=m.high/np.linalg.norm(x,axis=1)[:,None]
    return x

def pulse(m,rng):
    # Near-boundary twists of a short edge.
    F=forms(m)*SCALE
    P=np.nonzero(m.chord<.94)[0]
    a=rng.uniform(-1.3,-.25,(len(P),1))
    v=(F[0,P]*a+F[1,P]*rng.choice([-1.,1.],size=a.shape)+rng.normal(size=(len(P),47))*.02)
    return v*m.high/np.linalg.norm(v,axis=1)[:,None]

def run(l,cap,coef,floor,epochs=15,prefix=None):
    now=time.time()
    rng=np.random.default_rng(42)
    m,z=load(l,cap)
    P=np.nonzero(m.chord<1.18)[0]
    alt=read(l,cap,"0.2_0.0")
    reg=learn.sample(m,z)
    init=moments(m,P,reg)
    attacks=[np.load(WORK/f"reps{l}_{cap}_{code}.npy") for code in ('0','0.2_0.0','1')]
    bad=np.vstack(attacks+[pulse(m,rng),pulse(m,rng)])
    bad*=np.minimum(1,m.high/np.linalg.norm(bad,axis=1))[:,None]
    support=moments(m,P,bad)
    typical=init+.4*support
    pairs=[Pair(m,p,rng) for p in P]
    print("prepared",len(P),time.time()-now,flush=True)
    total=0.
    for k in range(epochs):
        t=time.time()
        fit=np.array([p.solve(c) for p,c in zip(pairs,typical)])
        tilted=alt.copy()
        tilted[P]=fit
        total=tilted if k==0 else total*(.75)+tilted*.25
        model=penalize(m,polynomial(m,total),coef,floor)
        tb=time.time()
        mist=scores(model,bad)
        zz=bad[mist.argsort()[:7]]
        trial=np.vstack((starts(m,rng,15),pulse(m,rng)[:5],zz))
        resp=np.array([projected_descent(model,x) for x in trial])
        bad=np.vstack((bad,resp))
        score=scores(model,bad)
        delta=score.min()
        worst=bad[score.argmin()]
        val=scores(model,z)
        print(k,"time",round(tb-t,2),round(time.time()-t,2),"val",np.round(np.quantile(val,[0,.5]),4),"attack",np.round(np.quantile(score,[0,.01,.1,.5]),4),"worst norm",round(np.linalg.norm(worst),3),"fourth",round(sum(np.linalg.norm((m.V@worst).reshape(25,2),axis=1)**4),4),flush=True)
        ixs=np.argsort(score)
        keep=ixs[:80]
        important=bad[keep]
        wt=np.clip(.015-score[keep],1e-6,1.)**1.5
        wt/=wt.sum()
        target=moments(m,P,important,wt)
        typical=.7*typical+.3*(init+.05*support+(.45 if delta<-.02 else .3)*target)
        name=prefix if prefix is not None else f"game{coef}"
        np.savez(WORK/f"{name}_{k}.npz",alt=total,bad=bad,score=score)
if __name__=="__main__":
    run(0,620,float(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]))
