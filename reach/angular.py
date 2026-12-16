"""One-dimensional angular and Delaunay test along the 430 line."""
from source import A, get, require, geometry, dot
import numpy as np

edges,p,q,ell,s=get(4)[4:9]
tris=[]
for x,y,z in geometry.triangle_list(edges):
    tris.append(((x,y,z),tuple(edges.index(tuple(sorted(a))) for a in [(y,z),(x,z),(x,y)])))


def angle(u,v,w):
    return ((u-v*w)/((1-v*v)*(1-w*w)).sqrt()).acos()


def determinant(x,y,z):
    return 1-x*x-y*y-z*z+2*x*y*z


def derivatives(V):
    f=[-2*A.pi() for _ in range(25)]
    g=[[A(0) for _ in edges] for _ in range(25)]
    for face,trip in tris:
        c=[V[k] for k in trip]
        root=determinant(*c).sqrt()
        for i,k in enumerate(trip):
            x,y,z=c[i],c[i-2],c[i-1]
            u,v,w=face[i],face[i-2],face[i-1]
            f[u]+=angle(x,y,z)
            g[u][k]-=1/root
            g[v][k]+=(z-x*y)/((1-x*x)*root)
            g[w][k]+=(y-x*z)/((1-x*x)*root)
    return f,g


def hess(f,u,center,rad):
    mid=[x.mid() for x in f]
    d=[f[i-2]*f[i-1]-f[i] for i in range(3)]
    require(all(-1<x<1 for x in f))
    H=determinant(*mid)+2*dot(d,[x-y for x,y in zip(f,mid)])
    # The arguments lie in the Euclidean ball as well as the box.
    # The quadratic part of the determinant is h^T (Gram - 2 I) h.
    require(determinant(*center)>0)
    grad=[center[i-2]*center[i-1]-center[i] for i in range(3)]
    H2=determinant(*center)-2*rad*dot(grad,grad).sqrt()-2*rad**2-2*(rad/A(3).sqrt())**3
    H=max(H.lower(),H2.lower()).union(H.upper())
    require(H>0)
    root=H.sqrt()
    rows=[]
    for i,x in enumerate(f):
        y,z=f[i-2],f[i-1]
        a,b,c=u[i],u[i-2],u[i-1]
        v=(b*(z-x*y)+c*(y-x*z))/(1-x*x)
        t=(v-a)/H
        diag=((2*x*v-b*y-c*z)/(1-x*x)-t*d[i])/root
        off=((c-x*b)/(1-x*x)-t*d[i-2])/root
        off2=((b-x*c)/(1-x*x)-t*d[i-1])/root
        rows.append((diag+abs(off)+abs(off2)).upper())
    return rows


def bound_hess(V,mu,radius,steps=4):
    total=[A(0) for _ in edges]
    for face,trip in tris:
        u=[mu[v] for v in face]
        vv=[V[k] for k in trip]
        top=[A(0)]*3
        for n in range(1,steps+1):
            t=radius*n/steps
            c=[x+A(0,t.abs_upper()) for x in vv]
            rows=hess(c,u,vv,t)
            for i,v in enumerate(rows):
                top[i]+=v*(2*steps+1-2*n)/steps**2
        for k,r in zip(trip,top):
            total[k]+=r
    return [a.upper() for a in total]



def tail(left,radius,start=A('.27')):
    p0,d,key=(p,[-z for z in s],66) if left else (q,s,16)
    i,j=edges[key]
    k,l=[v for f,t in tris if key in t for v in f if v not in (i,j)]
    mask=[edges.index(tuple(sorted(a))) for a in [(i,j),(i,k),(j,k),(i,l),(j,l)]]
    for sign in [0,1]:
        v=[1,-1+sign,-1+sign,-sign,-sign]
        slope=dot(v,[d[m] for m in mask])
        require(slope<0)
        require(1+dot(v,[p0[m] for m in mask])+slope*start+radius*A(3).sqrt()<0)
    return p0,d,mask


def check(p0,d,mask,radius,a,b):
    half=(b-a)/2
    V=[p+(a+b)*v/2 for p,v in zip(p0,d)]
    rad=(radius**2+half**2).sqrt()
    t=[V[k] for k in mask]
    require(all(x+rad<1 for x in t))
    r=(((1-t[1])*(1-t[2]))/((1-t[3])*(1-t[4]))).sqrt()
    cap=rad*sum(1/(1-u-rad)**2 for u in t[1:]).sqrt()/2
    S=None
    for rat in [r*(-cap).exp(),r*cap.exp()]:
        h=[1+rat,-1,-1,-rat,-rat]
        base=1+rat+dot(t,h)
        n=[A(0) for _ in edges]
        for k,v in zip(mask,h):
            n[k]=v
        slope=dot(n,d)
        if base+abs(slope)*half+radius*(dot(n,n)-slope**2).sqrt()<0:
            continue
        if b>A('.20'):
            return False
        if S is None:
            F,G=derivatives(V)
            f=np.array(F,float);g=np.array(G,float)
            S=np.eye(69)-np.outer(np.array(d,float),np.array(d,float))
        # Untrusted proposal. The exact dot products below check the bound.
        mu=-np.linalg.solve(g@S@g.T+np.eye(25),g@S@np.array(n,float)+30*f)
        mu=[A(x) for x in mu.tolist()]
        L=[z+dot(mu,row) for z,row in zip(n,zip(*G))]
        H=bound_hess(V,mu,rad)
        slope=dot(L,d)
        pg=[z-slope*t for z,t in zip(L,d)]
        c=base+dot(mu,F)+abs(slope)*half
        c+=half*radius*sum((x*y)**2 for x,y in zip(H,d)).sqrt()
        c+=half**2*max(A(0),max(H))/2
        ok=False
        for g0 in range(20,101,2):
            gamma=A(g0)
            if not max(H)<gamma:
                continue
            cost=c+(gamma*radius**2+sum(z*z/(gamma-x) for z,x in zip(pg,H)))/2
            if cost<0:
                ok=True
                break
        if not ok:
            return False
    return True


def prove(radius,uv):
    require(radius<A('.081') and 0<uv<A('.27'))
    require(radius**2+uv**2<=A('.01'))
    for side in [True,False]:
        params=tail(side,radius)
        nodes=0
        def visit(a,b,n):
            nonlocal nodes
            nodes+=1
            if check(*params,radius,a,b):
                return
            require(n<15,f'projected interval {a} {b} unresolved')
            mid=(a+b)/2
            visit(a,mid,n+1)
            visit(mid,b,n+1)
        visit(uv,A('.27'),0)
        print('Endpoint',0 if side else 1,'visited intervals',nodes)
    print('All graph 430 cases within line distance',radius,'covered.')


if __name__=="__main__":
    prove(A('.042'),A('.0907'))
