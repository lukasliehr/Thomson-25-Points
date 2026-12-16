"""Use the 429 critical reference measured on the 430 edge set."""
from plane import MATCH
from source import A, Mat, get, tube, geometry, kernel, dot, require
from centers import read
from kernel import eye, positive, midmat, numeric, vertices, pairs, cross
import numpy as np


def data():
    x,t=read(429)[:2]
    perm=[ord(c)-97 for c in MATCH]
    require(sorted(perm)==list(vertices))
    p=[x[perm.index(i)] for i in vertices]
    T=[t[2*perm.index(i//2)+i%2] for i in range(50)]
    R=Mat([cross(p[i//2],T[i]) for i in range(50)])
    e=kernel.edges
    D=Mat(69,50)
    for k,(i,j) in enumerate(e):
        for a,b in [(i,j),(j,i)]:
            for c in [2*a,2*a+1]:
                D[k,c]=dot(T[c],p[b])
    return p,T,R,D,e


def angular(P,edges):
    tri=geometry.triangle_list(edges)
    n=25
    S=Mat(n,n)
    for f in tri:
        sides=[(f[i-2],f[i-1]) for i in range(3)]
        c=[dot(P[i],P[j]) for i,j in sides]
        require(all(0<x<A(".78") and 1-x*x<A(".90")**2 for x in c))
        for k,b in enumerate([10,13,21,50]):
            geometry.profile(c,b,A(k+1)/50,A(["5.4","6.5","8.5","12.6"][k]))
        for (i,j),u in zip(sides,c):
            h=(sum(c)-1-2*u)/((1+u)*geometry.det(c).sqrt())/2
            S[i,j]+=h
            S[j,i]+=h
            S[i,i]-=u*h
            S[j,j]-=u*h
    groups=list(range(len(tri)))
    for i,j in edges:
        a,b=[t for t,f in enumerate(tri) if i in f and j in f]
        k,l=[v for t in (a,b) for v in tri[t] if v not in (i,j)]
        normal=cross(P[i],P[j])
        require(dot(P[k],normal)*dot(P[l],normal)<0)
        if groups[a]!=groups[b] and geometry.safe_fold(P,i,j,k,l):
            groups=[groups[a] if t==groups[b] else t for t in groups]
    main=max(groups,key=groups.count)
    for _ in range(2):
        for i in vertices:
            pos={}
            angles={}
            for t,f in enumerate(tri):
                if i not in f:
                    continue
                j,k=[v for v in f if v!=i]
                if dot(P[i],cross(P[j],P[k]))<0:
                    j,k=k,j
                pos[j]=k
                u,v,w=dot(P[i],P[j]),dot(P[i],P[k]),dot(P[j],P[k])
                angles[t]=((w-u*v)/((1-u*u)*(1-v*v)).sqrt()).acos()
            require(4<=len(angles)==len(pos)<=6)
            first=next(iter(pos))
            v=first
            for j in range(len(angles)):
                require(v!=first or j==0)
                v=pos[v]
            require(v==first)
            total=sum(angles.values())
            require(abs(total-2*A.pi())<A('.001'))
            unresolved=[t for t in angles if groups[t]!=main]
            if len(unresolved)==1:
                a=unresolved[0]
                x=total-2*angles[a]
                gap=A('.08')*A('8.25')*A(2*len(angles)).sqrt()
                if x>gap and 2*A.pi()-x>gap:
                    groups=[main if t==groups[a] else t for t in groups]
    require(len(set(groups))==1)
    p=Mat(P)
    B=p.transpose()*p
    E=eye(3)
    positive(B-E*A('8.3'))
    require(sum(x*x for x in (B-E*(A(25)/3)).entries())<A('.04')**2)
    require(sum(sum(row)**2 for row in zip(*P))<A('.002')**2)
    L=eye(n)-p*B.inv()*p.transpose()
    m=L*Mat([[1]]*n)
    positive(S+eye(n)-L*A('1.88')+m*m.transpose()/10)
    geometry.scalars()


def compute():
    P,T,R,D,e=data()
    angular(P,e)
    H=R*R.transpose()
    for i,j in pairs:
        u=dot(P[i],P[j])
        v=1/(2-2*u).sqrt()
        ids=[2*i,2*i+1,2*j,2*j+1]
        l={a:dot(T[a],P[j if a//2==i else i]) for a in ids}
        for a in ids:
            for b in ids:
                h=-u*int(a==b) if a//2==b//2 else dot(T[a],T[b])
                H[a,b]+=v**3*h+3*v**5*l[a]*l[b]
    G=D.transpose()*D+R*R.transpose()
    H=A('.6')*H+A('.187')*G
    U=np.linalg.inv(np.linalg.cholesky(numeric(G)))
    values,B=np.linalg.eigh(U@numeric(H)@U.T)
    V=midmat((U.T@B)*1.000001)
    M=[A(float(x))-A('.000001') for x in values]
    h=V.transpose()*H*V
    for i in range(50):
        h[i,i]-=M[i]
    positive(h)
    positive(V.transpose()*G*V-eye(50))
    tube.metric(P,T,D,V*A('.98'),False,e)
    require(A('1.88')/A('.98')/(1-A('.48')**2/4).sqrt()<A('1.99'))
    require(A('.91')/A('.98')**3<A('.97'))
    require(A('.90')/A(8).sqrt()<A('.32'))
    radius=A('.08')
    d=A('.48')
    k=radius+A('2.2')*d*d
    for step in map(A,['.20','.15','.13','.121','.11','.105','.10']):
        for z in [step,k]:
            require(radius+A('.97')*z**2+A('.32')*d**3+A('.24')*d**4<z)
        k=step
        d=A('1.99')*k
    require(A('243.81370280')-A('1e-9')*A('.48')-A('.187')*k*k/2>A('243.812760299'))
    return P,T,V,M,k


if __name__=="__main__":
    P,T,V,M,k=compute()
    args=tube.quadratic_rows(P,T,V,V*(k/A('.14')),True)
    tube.square_test(*args,M,False,k)
    tube.tick("Verified 429 on the 430 edge set at radius .08")
