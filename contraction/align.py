"""Check localization via frames, then via the linearized edge map."""
from kernel import *

def coefficients(P,eps):
    arcs=edges+[(j,i) for i,j in edges]
    tri=[(i,j,k) for i,j in edges for k in vertices if j<k and (i,k) in edges and (j,k) in edges]
    require(len(tri)==46 and all(sum(i in e for e in edges)<=6 for i in vertices))
    links=[(i,j,None) for i,j in edges]+[(a,b,c) for f in tri for a,b,c in [(f[0],f[1],f[2]),(f[1],f[0],f[2]),(f[2],f[0],f[1])]]
    B=Mat(len(links),138)
    J=Mat(len(links),69)
    axes=[]
    costs=[A(0) for _ in edges]
    turn=[A(0) for _ in arcs]
    for s,(i,j,k) in enumerate(links):
        a,b=arcs.index((i,j)),arcs.index((j,i) if k is None else (i,k))
        B[s,a],B[s,b]=-1,1
        span=[a%69] if k is None else [a%69,b%69,arcs.index((j,k))%69]
        d=[(2-2*dot(P[u],P[v])).sqrt() for u,v in (edges[t] for t in span)]
        r=[x+A(0,eps) for x in d]
        weight=3 if k is None else 1
        if k is None:
            v=cross(P[i],P[j])
            axes.append([x/dot(v,v).sqrt() for x in v])
            J[s,span[0]]=1/(1-d[0]**2/4).sqrt()
            h=r[0]/4/(1-r[0]**2/4).sqrt()**3
        else:
            axes.append(P[i])
            det=dot(P[i],cross(P[j],P[k]))
            require(abs(det)>A('.39'))
            u,v,w=[1-x*x/2 for x in d]
            for t,x,y in zip(span,d,[(v-u*w)/(1-u*u),(u-v*w)/(1-v*v),-1]):
                J[s,t]=-x*y/det
            def part(indices,count):
                r=[(x+(2*k-count)*eps/count).union(x+(2*k+2-count)*eps/count) for x,k in zip(d,indices)]
                u,v,w=[1-x*x/2 for x in r]
                center=[x.mid() for x in (u,v,w)]
                z1,z2,z3=center
                g=1-z1*z1-z2*z2-z3*z3+2*z1*z2*z3
                deriv=[v*w-u,u*w-v,u*v-w]
                g+=dot([u-z1,v-z2,w-z3],deriv)*2
                require(g>0)
                p=(v-u*w)/(1-u*u)
                q=(u-v*w)/(1-v*v)
                grad=[p,q,-1]
                dg=[[(2*u*p-w)/(1-u*u),1/(1-u*u),-u/(1-u*u)],
                    [1/(1-v*v),(2*v*q-w)/(1-v*v),-v/(1-v*v)],[0,0,0]]
                hs=[(r[x]*r[y]*(dg[x][y]-grad[x]*deriv[y]/g)-int(x==y)*grad[x])/g.sqrt()
                    for x in range(3) for y in range(3)]
                return max((sum(dot(hs[3*l:3*l+3],[1,a,b]).abs_upper()**2 for l in range(3))/3).sqrt().abs_upper() for a in [-1,1] for b in [-1,1])
            from itertools import product
            count=3
            h=max(part(x,count).abs_upper() for x in product(range(count), repeat=3))
        n=A(len(span))
        h=h.abs_upper()
        c=sum(abs(J[s,t]) for t in span)+eps*n*h/2
        require(0<eps*c and eps*c<1)
        sigma=2*(eps*c/2).tan()
        tau=eps*n.sqrt()*h/2+(sigma/(eps*c)-1)*c
        for t in span:
            costs[t]+=weight*tau*tau
        for t in [a,b]:
            turn[t]+=weight*sigma*sigma/2
    a,b=('.28','.066') if eps<A('.015') else ('.49','.105')
    require(all(x<A(a)**2 for x in costs) and all(x<A(b)**2 for x in turn))
    return B,J,axes,arcs

def frames(P,eps):
    B,J,axes,arcs=coefficients(P,eps)
    Bt=B.transpose()
    for i in range(138):
        for j in range(69):
            Bt[i,j]=3*Bt[i,j]
    L=Bt*B
    ones=Mat([[1]*138]*138)
    positive(L+ones-eye(138)*A('.124'))
    C=(L+ones).inv()*Bt
    U=Mat([[A(int(i==j))/sum(u==i for u,v in arcs) for j,k in arcs] for i in vertices])
    B0=U*C
    for i in range(25):
        for j in range(69):
            B0[i,j]=B0[i,j]/A(3).sqrt()
    G=B0*B0.transpose()
    Q=Mat([[G[i,j]*dot(P[i],P[j]) for j in vertices] for i in vertices])
    positive(eye(25)*A('1.10')**2-Q)
    Y=[]
    K=[]
    for a in range(3):
        F=Mat([[x*axes[j][a] for x in row] for j,row in enumerate(J.tolist())])
        V=C*F
        K+=V.tolist()
        Y.append((U*V).tolist())
    W=[cross([Y[k][i][e] for k in range(3)],P[i]) for i in vertices for e in range(69)]
    resp=Mat([[W[i*69+e][k] for e in range(69)] for i in vertices for k in range(3)])
    norm(Mat(K),'5')
    norm(resp,'1.40')
    print("Frame responses verified.",flush=True)

def edge_quadratic(P,T,D,inv,label):
    norm(D,'2.2')
    norm(inv,'1.37')
    proj=D*inv
    inv_rows=inv.tolist()
    Ws=[]
    for s,(i,j) in enumerate(edges):
        c=dot(P[i],P[j])
        r=(2-2*c).sqrt()
        require(abs(c)<A('.78') and r>A('.667'))
        ids=[2*i,2*i+1,2*j,2*j+1]
        Z=Mat([[(dot(T[a],T[b]) if a//2!=b//2 else -c*int(a==b))/(2*r)
                for b in ids] for a in ids])
        W=Mat([inv_rows[a] for a in ids])
        Ws.append((W.transpose()*Z*W))
        if s in SELECTED[label]:
            positive(eye(69)*A('.54')-Ws[-1])
            positive(eye(69)*A('.54')+Ws[-1])
    raw=Mat([w.entries() for w in Ws])
    G=raw*raw.transpose()
    positive(eye(69)*A('1.19')**2-proj*G*proj.transpose())
    print('Quadratic edge bounds verified.',flush=True)


def scalars(stationary=False):
    require(A('8.307')**2>69)
    if stationary:
        delta,eps,alpha,beta,d0,mx=map(A,['.108','.013','.28','.066','.300','.013'])
        steps=['.2','.155','.145','.14']
    else:
        delta,eps,alpha,beta,d0,mx=map(A,['.08307','.02','.49','.105','.325','.0102'])
        steps=['.15','.105','.099','.098','.097']
    V=(A('5')+A('2.84')*alpha)*delta/(1-A('2.84')*beta)
    require(A('2.84')**2*A('.124')>1)
    require(1+(1-2*V**2/138).sqrt()>10/A('5.1'))
    d=A('1.40')*delta+A(2).sqrt()*A('1.10')*(alpha*delta+beta*V)+A('5.1')*V*V/138
    require(d<d0)
    b=mx*(1+eps/A('1.334'))
    def remainder(d):
        return A('.36')*d**3+A('.4')*d**4
    require(A('.4')>A('.78')*A(6).sqrt()/(8*A('.667')))
    require(A('.36')>1/A(8).sqrt())
    require(A('1.37')/(1-A('.325')**2/4).sqrt()<A('1.39'))
    k=d0*A('2.2')
    for s in map(A,steps):
        for z in [s,k]:
            require(delta*(1+eps/A('1.334'))+A('1.19')*z**2+remainder(d)<z)
        k=s
        d=A('1.39')*k
    require(b+A('.54')*k*k+remainder(d)<A('.027' if stationary else '.0165'))


def orientation(P):
    tri=[(i,j,k) for i,j in edges for k in vertices if j<k and (i,k) in edges and (j,k) in edges]
    groups=list(range(len(tri)))
    for i,j in edges:
        adj=[a for a,f in enumerate(tri) if i in f and j in f]
        require(len(adj)==2)
        sides=[]
        for a in adj:
            k=next(b for b in tri[a] if b not in (i,j))
            c=[dot(P[u],P[v]) for u,v in [(i,j),(i,k),(j,k)]]
            u,v,w=[1-((2-2*t).sqrt()+A(0,A('.02')))**2/2 for t in c]
            h,g,f=c
            det=1-h*h-g*g-f*f+2*h*g*f+2*dot([u-h,v-g,w-f],[v*w-u,u*w-v,u*v-w])
            require(det>0)
            s=(1-u*u).sqrt()
            sides.append([v,(w-u*v)/s,det.sqrt()/s])
        d=[x-y for x,y in zip(*sides)]
        if sum(x.abs_upper()**2 for x in d)<A('.58')**2:
            a,b=adj
            groups=[groups[a] if k==groups[b] else k for k in groups]
    require(len(set(groups))==1)


def run(label=0):
    P,T,R,D,inv=central(label)
    orientation(P)
    frames(P,A('.02'))
    edge_quadratic(P,T,D,inv,label)
    scalars()
    print("Center",label,"verified ||Dt|| <= 0.097, two weighted norms <= 0.0165.")

if __name__=='__main__':
    run(0)
    run(1)
