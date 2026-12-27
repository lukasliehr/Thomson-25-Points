"""Branch and bound pilot for the next window, with active adversarial sample generation."""
from adaptive import *
import subprocess
from scipy.optimize import minimize

class List:
    def __init__(self,l,cap,tag):
        self.l=l;self.cap=cap;self.R=cap*.001
        self.sh=make_shell(l,cap)
        self.signs=symmetry.certify(l)
        self.dest=WORK/f'{l}_{tag}'
        self.raw=[]
        for path in sorted(self.dest.glob('q*.npz')):
            st,nu=loadfile(path)
            self.raw.append(prove(self.sh,cap,st,nu))
        self.q=symmetry.reflected(self.raw,self.signs,high=A(cap)/1000)
        self.planes=check.halfspaces(l,self.sh.high,base=symmetry.folded_lines(l))
        print('inputs',l,'polys',len(self.q),'planes',len(self.planes),flush=True)
        self.a=self.planes[:,:7]
        self.b=self.planes[:,7]/self.R
        self.idx=sorted(set().union(*self.q))
        self.mats=np.array([[p.get(i,0) for i in self.idx] for p in self.q])
        self.ind=np.array([list(i)+[7]*(4-len(i)) for i in self.idx])
        self.gr=np.zeros((len(self.idx),8,len(self.idx)))
        for k,i in enumerate(self.idx):
            for j in i:self.gr[k,j,self.idx.index(i[:i.index(j)]+i[i.index(j)+1:])]+=1
        self.matg=(self.mats@self.gr.reshape(len(self.idx),-1)).reshape(len(self.mats),8,-1)[:,:7].reshape(-1,len(self.idx))
    def calc(self,t):
        x=np.r_[t,1.]
        e=x[self.ind].prod(axis=1)
        return self.mats@e,(self.matg@e).reshape(-1,7)
    def sharp(self,t):
        def joint(x):
            v,g=self.calc(x[:7])
            d=np.maximum(self.a@x[:7]-self.b,0)
            return np.r_[x[-1]-v,1-x[:7]@x[:7]-d*d],np.vstack([np.c_[-g,np.ones(len(v))],np.c_[-2*x[:7]-2*d[:,None]*self.a,np.zeros(len(d))]])
        x=minimize(lambda x:(x[-1],np.r_[np.zeros(7),1]),np.r_[t,max(self.calc(t)[0])],jac=True,method='SLSQP',constraints={'type':'ineq','fun':lambda x:joint(x)[0],'jac':lambda x:joint(x)[1]},bounds=[(0.,1.)]+[(-1.,1.)]*6+[(None,None)],options={'maxiter':80,'ftol':1e-10})
        return x.x,x.success
    def cover(self,jobs,width):
        n=len(self.raw)
        order=[k*n+j for j in range(min(n,3)) for k in range(len(self.q)//n)]
        order+=sorted(set(range(len(self.q)))-set(order))
        header=[7,check.down(self.sh.high),len(self.planes),len(self.q),width,-jobs,len(self.q)]
        data=np.concatenate([header,self.planes.ravel(),*[check.tensors(self.q[j]) for j in order]]).astype('<f8')
        dest=self.dest
        data.tofile(dest/'cover.in')
        t0=time.time()
        p=subprocess.run([WORK/'ordered',dest/'cover.in',dest/'cover.out','1'],text=True,capture_output=True)
        print('cover',p.returncode,'time',round(time.time()-t0,2),p.stdout[:350],flush=True)
        assert p.returncode in (0,1)
        if p.returncode==0:return None
        return np.fromfile(dest/'cover.out').reshape(-1,9)[:,:7]
    def seek(self,source):
        rng=np.random.default_rng(128)
        if source is None:return
        top=[]
        for t in source:
            x,ok=self.sharp(t)
            if ok and x[-1]<.002 and all(np.linalg.norm(x-y)>.0002 for y in top):top.append(x)
        top=sorted(top,key=lambda x:x[-1])
        print(len(top),'distinct',sum(x[-1]<0 for x in top),'negative',flush=True)
        if len(top):
            print(np.array(top)[:18],flush=True)
        extra=self.dest/'extra.npy'
        p0=np.load(extra) if extra.exists() else np.empty((0,7))
        if top:
            add=np.array(top)[:,:7]*self.R
            samples=add.repeat(10,axis=0)+rng.normal(size=(len(add)*10,7))*.014
            p0=np.vstack([p0,add,samples])
        np.save(extra,np.vstack([p0,source*self.R]))
    def random(self,count):
        rng=np.random.default_rng(45)
        m=Model(self.l,1)
        P=m.weak_points(rng,count,size=self.R)
        P=P[P[:,0]>=0]/self.R
        vals=np.max([polvalue(p,P) for p in self.q],axis=0)
        print('random',count,'targets',sum(vals<.001),'min',vals.min(),flush=True)
        return P[vals.argsort()[:min(250,len(P))]]

if __name__=='__main__':
    l,cap,tag=sys.argv[1:4]
    t0=time.time()
    x=List(int(l),int(cap),tag)
    print('prep time',time.time()-t0,flush=True)
    arg=sys.argv[4]
    if arg=='random':x.seek(x.random(18000))
    else:x.seek(x.cover(int(sys.argv[5]),float(arg)))
