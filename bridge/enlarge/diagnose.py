"""Find adversarial values of the proposed quartic lower bounds."""
from fit import *
import copy
KEYS=[[],[0],[0,0],[1,1],[2,2],[3,3],[0,0,0],[0,1,1],[0,2,2],[0,3,3],[1,2,3],
      [0]*4,[0,0,1,1],[1]*4,[2]*4,[2,2,3,3],[3]*4,[0,0,2,2],[0,0,3,3],[1,1,2,2],[1,1,3,3],[0,1,2,3]]
def taylor_coeff(m,alternative=None):
    rng=np.random.default_rng(42)
    a=rng.normal(size=(100,4))*SCALE/2
    u=np.repeat(a[:,:,None],300,axis=2)
    x,v,C,D,y,t=parts(m.stretch,u)
    H=x*x+v*v+2*C
    p2=(3*x*x-H)/2
    p3=-x*C-v*D+1.5*x*H-2.5*x**3
    p4=-(C*C+D*D)/2+3*x*(x*C+v*D)+3*H*H/8-15*x*x*H/4+35*x**4/8
    T=-.8*x+.6*(y+p2)+.4*(p3-x*y)+.2*(p4+y*p2-t*t/2)
    if alternative is not None:
        T=np.einsum('npd,pd->np',monomials(m.stretch,u),alternative)
    return np.linalg.lstsq(basis(a),T,rcond=None)[0].T

def forms(m):
    return np.ascontiguousarray(np.concatenate((m.forms[:,2:4]-m.forms[:,:2],m.forms[:,2:4]+m.forms[:,:2]),axis=1).transpose(1,0,2)/SCALE)
def coeffs(m,alt=1):
    if isinstance(alt,int):alt=taylor_coeff(m,check.majorants(m.label,alt))
    return (taylor_coeff(m)-alt)/m.chord[:,None]

def polynomial(m,alt):
    f=forms(m)
    coeff=coeffs(m,alt)
    q=coeff.T.copy()
    op=f.reshape(1200,47)
    c=m.reference+q[0].sum()
    def energy(z):
        scale=min(1.,m.high*1.001/max(1e-10,np.linalg.norm(z)))
        z=z*scale
        x,y,v,t=(op@z).reshape(4,300)
        xx,yy,vv,tt=x*x,y*y,v*v,t*t
        # Quartic gradient and energy by homogeneous degree
        a2,b2,c2,d2=2*q[2]*x,2*q[3]*y,2*q[4]*v,2*q[5]*t
        a3=3*q[6]*xx+q[7]*yy+q[8]*vv+q[9]*tt
        b3=2*q[7]*x*y+q[10]*v*t
        c3=2*q[8]*x*v+q[10]*y*t
        d3=2*q[9]*x*t+q[10]*y*v
        a4=2*x*(2*q[11]*xx+q[12]*yy+q[17]*vv+q[18]*tt)+q[21]*y*v*t
        b4=2*y*(2*q[13]*yy+q[12]*xx+q[19]*vv+q[20]*tt)+q[21]*x*v*t
        c4=2*v*(2*q[14]*vv+q[15]*tt+q[17]*xx+q[19]*yy)+q[21]*x*y*t
        d4=2*t*(2*q[16]*tt+q[15]*vv+q[18]*xx+q[20]*yy)+q[21]*x*y*v
        E=c+q[1]@x+.5*(x@a2+y@b2+v@c2+t@d2)+(x@a3+y@b3+v@c3+t@d3)/3+.25*(x@a4+y@b4+v@c4+t@d4)
        g=np.concatenate((q[1]+a2+a3+a4,b2+b3+b4,c2+c3+c4,d2+d3+d4))@op
        if scale<1.:
            g=scale*(g-z*((z@g)/(z@z)))
        return E,g
    p=copy.copy(m)
    p.energy=energy
    return p

def minima(m,z,alt,low=None,high=None,count=50):
    p=polynomial(m,alt)
    if low:p.low=low
    if high:p.high=high
    print("shell",p.low,p.high,"origin",p.energy(np.zeros(N))[0],"valleys",np.quantile([p.energy(x)[0] for x in z],[0,.5,1]),flush=True)
    t0=time.time()
    rng=np.random.default_rng(21)
    out=[descent(p,x) for x in z[rng.choice(len(z),16,replace=False)]]
    out+=list(initial(p,count))
    out=[x for _,x in sorted([(p.energy(x)[0],x) for x in out],key=lambda t:t[0])]
    reps=[]
    for x in out:
        if all(np.linalg.norm(x-y)>.025 for y in reps):reps.append(x)
    reps=np.array(reps)
    f=features(m,reps)
    print("time",time.time()-t0,"distinct",len(reps),"negative count",sum(p.energy(x)[0]<0 for x in reps))
    print("q, E, norm, normw, maxpair, force, Euler, Phi, old q cost")
    print(np.column_stack(([p.energy(x)[0] for x in reps],f[:,:7],f[:,-1]))[:10])
    return reps
def read(l,cap,code):
    if code in ('0','1'):return int(code)
    return np.load(WORK/f"lp{l}_{cap}_{code}.npy")
def report(l,cap,code):
    m,z=load(l,cap)
    alt=read(l,cap,code)
    reps=minima(m,z,alt)
    np.save(WORK/f"reps{l}_{cap}_{code}.npy",reps)
    return reps
if __name__=="__main__":
    for code in sys.argv[3:]:
        report(int(sys.argv[1]),int(sys.argv[2]),code)
