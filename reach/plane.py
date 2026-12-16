"""Rank-two quartic certificates in the plane of the matched 430 and 429 references."""
from preflight import bound, jets
from source import A,Mat,get,tube,geometry,kernel,dot,require
from kernel import norm,vertices
from pathlib import Path
from centers import read

HERE=Path(__file__).resolve().parent
MATCH='fgoneabhpwvumdcirqxytlkjs'


def plane():
    _,_,_,_,e,p,q,length,s,_=get(4)
    X,_,_,_,f=read(429)
    perm=[ord(c)-97 for c in MATCH]
    require(sorted(perm)==list(vertices))
    require(len({tuple(sorted((perm[i],perm[j]))) for i,j in f}&set(e))==68)
    R=[X[perm.index(i)] for i in vertices]
    r=[dot(R[i],R[j]) for i,j in e]
    z=[a-b for a,b in zip(r,p)]
    u=dot(s,z)
    z=[x-u*y for x,y in zip(z,s)]
    v=dot(z,z).sqrt()
    require(v>A('.255') and u<A('-.042'))
    t=[x/v for x in z]
    return e,p,[s,t],length,u,v


def chart(label):
    rows=(HERE/f"two{label}.txt").read_text().splitlines()
    n=10**14
    w1,w2,beta=[A(int(i))/n for i in rows[0].split()]
    require(beta>0 and len(rows)==26)
    P,T=[],[]
    for row in rows[1:]:
        a,b=map(int,row.split())
        k=A(2)/(n*n+a*a+b*b)
        P.append([k*n*n-1,k*n*a,k*n*b])
        T.extend([[-k*n*a,1-k*a*a,-k*a*b],[-k*n*b,-k*a*b,1-k*b*b]])
    R=Mat([kernel.cross(P[i//2],T[i]) for i in range(50)])
    return P,T,R,[w1,w2],beta


def fields(label):
    P,T,R,w,beta=chart(label)
    e,p,axes,_,_,_=plane()
    V=[dot(P[i],P[j])-c for (i,j),c in zip(e,p)]
    center=[dot(d,V) for d in axes]
    residual=[a-center[0]*b-center[1]*c for a,b,c in zip(V,*axes)]
    height=dot(residual,residual).sqrt()
    D=Mat(69,50)
    for k0,(i,j) in enumerate(e):
        for a,b in [(i,j),(j,i)]:
            for c in [2*a,2*a+1]:
                D[k0,c]=dot(T[c],P[b])
    E,V,M=jets(P,T,R,D,axes,w,beta)
    return E,center,height,w,beta,P,T,R,D,e,axes,V,M


def certify(label,full=True):
    print("Station",label,flush=True)
    E,center,height,w,beta,P,T,R,D,e,axes,V,M=fields(label)
    geometry.stress(P,e)
    geometry.orientation(P,e)
    geometry.scalars()
    tube.metric(P,T,D,V,False,e)
    K=tube.contract(False)
    for s,b in zip(axes,['.321','.388']):
        Z=bound(P,T,V,e,s)
        norm(Z,b)
    if full:
        args=tube.quadratic_rows(P,T,V,V*(K/A('.14')),True)
        tube.square_test(*args,M,False,K)
        tube.tick("Verified projection station "+str(label))


if __name__=="__main__":
    import sys
    for label in ([int(sys.argv[1])] if len(sys.argv)>1 else list(range(6))):
        certify(label)
