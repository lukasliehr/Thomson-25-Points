"""Align a candidate for the minimum by a spherical area expansion."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"contraction"))
from kernel import A, Mat, central, positive, dot, edges, require, eye, vertices

def triangle_list(edges):
    tri=[(i,j,k) for i,j in edges for k in vertices
         if j<k and (i,k) in edges and (j,k) in edges]
    require(len(tri)==46 and len(edges)==len(set(edges))==69)
    require(all(sum(i in e for e in edges)<=6 for i in vertices))
    require(all(sum(i in f and j in f for f in tri)==2 for i,j in edges))
    return tri

def det(c):
    a,b,d=c
    return 1-a*a-b*b-d*d+2*a*b*d

def profile(c,bound,radius,angle):
    # Cover the Euclidean error ball by subboxes, discarding outside boxes.
    count=0
    def visit(a,b,n):
        nonlocal count
        count+=1
        if sum(max(0,x,-y)**2 for x,y in zip(a,b))>n*n:
            return
        I=[u+(A(x)/n).union(A(y)/n)*radius for u,x,y in zip(c,a,b)]
        M=[x.mid() for x in I]
        e=[I[i-2]*I[i-1]-I[i] for i in range(3)]
        g=det(M)+sum(2*t*(x-y) for t,x,y in zip(e,I,M))
        if g>0:
            s=g.sqrt()
            for i,x in enumerate(I):
                y,z=I[i-2],I[i-1]
                v=(y+z-1-x)/(1+x)
                p=1/(1+x)
                # Gershgorin upper bound on -Hessian of the area.
                row=(y+z)*p*p+v*e[i]/g
                row+=abs(p-v*e[i-2]/g)+abs(p-v*e[i-1]/g)
                if not row<bound*s:
                    break
            else:
                angles_ok=True
                for z in range(3):
                    u,v,d=I[z-2],I[z-1],I[z]
                    if not (1+((v-u*d)/(1-u*u))**2+((u-v*d)/(1-v*v))**2 < angle*angle*g):
                        angles_ok=False
                if angles_ok:
                    return
        require(n<2**32,"triangle subdivision cap")
        i=max(range(3),key=lambda j:b[j]-a[j])
        lo,hi=[2*k for k in a],[2*k for k in b]
        u,v=hi.copy(),lo.copy()
        u[i]=v[i]=a[i]+b[i]
        visit(lo,u,2*n)
        visit(v,hi,2*n)
    visit([-1]*3,[1]*3,1)
    return count

def stress(P,edges,*,exterior_radius=None):
    S=Mat(25,25)
    tri=triangle_list(edges)
    # The profiles have Taylor weights (7,5,3,1)/16.
    if exterior_radius is None:
        bounds=[10,13,21,50]
        radius,limit,sine=A(".1"),16,A(".87")
        angles=list(map(A,["5.4","6.5","8.5","12.6"]))
    else:
        # Only for a known oriented 430 triangulation in reach/caps.py.
        require(0<exterior_radius<=A(".091001"))
        bounds=[13,17,25,70]
        radius,limit,sine=exterior_radius,21,A(".90")
        angles=[A(1000)]*4
    require(sum(w*k for w,k in zip([7,5,3,1],bounds))<=limit*16)
    counts=[0]*4
    for f in tri:
        sides=[(f[i-2],f[i-1]) for i in range(3)]
        c=[dot(P[i],P[j]) for i,j in sides]
        require(all(0<x<A(".78") and 1-x*x<sine**2 for x in c))
        for k,b in enumerate(bounds):
            counts[k]+=profile(c,b,A(k+1)*radius/4,angles[k])
        for (i,j),u in zip(sides,c):
            h=(sum(c)-1-2*u)/((1+u)*det(c).sqrt())/2
            S[i,j]+=h
            S[j,i]+=h
            S[i,i]-=u*h
            S[j,j]-=u*h
    p=Mat(P)
    B=p.transpose()*p
    E=eye(3)
    positive(B-E*A('8.3'))
    require(sum(x*x for x in (B-E*(A(25)/3)).entries())<A('.04')**2)
    require(sum(sum(row)**2 for row in zip(*P))<A('.002')**2)
    L=eye(25)-p*B.inv()*p.transpose()
    m=L*Mat([[1]]*25)
    positive(S+eye(25)-L*A('1.88')+m*m.transpose()/10)
    print("Area certificates, visited boxes per radius",counts,flush=True)

def scalars():
    require(A('1.06')**2*A('8.3')>A('9.17'))
    require(A('.03')+A('1.06')*A('.002')<A('.033'))
    z2=(A('.16')+A('.1')*A('.033')**2)/A('.88')
    d2=z2+((A(5)/6+A('.04')+z2)/(A('8.3').sqrt()+(A('7.5')-z2).sqrt()))**2
    require(d2<A('.48')**2)
    print("Aligned distance < 0.48.",flush=True)

def safe_fold(P,i,j,k,l,limit=1500):
    # A finite search for a sufficient inequality. Unresolved pairs are skipped.
    u,v,w,x,y=[dot(P[a],P[b]) for a,b in [(i,j),(i,k),(j,k),(i,l),(j,l)]]
    C=[u,(v+w-x-y)/2,(v-w-x+y)/2,(v+w+x+y)/2,(v-w+x-y)/2]
    n=0
    alpha=A('.58')**2
    def visit(lo,hi):
        nonlocal n
        n+=1
        if n>limit:
            return False
        if sum(max(0,x,-y)**2 for x,y in zip(lo,hi))>1024**2:
            return True
        u,h,k,g,l=[z+A(x).union(A(y))/10240 for x,y,z in zip(lo,hi,C)]
        t=2/(1+u)
        q=2/(1-u)
        D=t*h*h+q*k*k
        S=t*g*g+q*l*l
        Z=t*h*g+q*k*l
        if D<alpha and (alpha-D)*(4-S-alpha)>Z*Z:
            return True
        weights=[2,2,4,1,1]
        idx=max(range(5),key=lambda j:weights[j]*(hi[j]-lo[j]))
        if hi[idx]-lo[idx]<=1:
            return False
        hi1=hi.copy()
        lo1=lo.copy()
        hi1[idx]=lo1[idx]=(lo[idx]+hi[idx])//2
        return visit(lo,hi1) and visit(lo1,hi)
    return visit([-1024]*5,[1024]*5)


def orientation(P,edges,*,reference_only=False):
    from kernel import cross
    from collections import Counter
    tri=triangle_list(edges)
    groups=list(range(len(tri)))
    for i,j in edges:
        a,b=[t for t,f in enumerate(tri) if i in f and j in f]
        k,l=[v for t in (a,b) for v in tri[t] if v not in (i,j)]
        normal=cross(P[i],P[j])
        require(dot(P[k],normal)*dot(P[l],normal)<0)
        if not reference_only and groups[a]!=groups[b] and safe_fold(P,i,j,k,l):
            groups=[groups[a] if t==groups[b] else t for t in groups]
    sizes=Counter(groups)
    if not reference_only:
        print("Triangle groups from adjacent pairs",sorted(sizes.values()),flush=True)
    main=max(sizes,key=sizes.get)
    angles={}
    for i in vertices:
        incident=[t for t,f in enumerate(tri) if i in f]
        require(4<=len(incident)<=6)
        links={}
        for t in incident:
            j,k=[v for v in tri[t] if v!=i]
            if dot(P[i],cross(P[j],P[k]))<0:
                j,k=k,j
            links[j]=k
            a,b,c=dot(P[i],P[j]),dot(P[i],P[k]),dot(P[j],P[k])
            angles[i,t]=((c-a*b)/((1-a*a)*(1-b*b)).sqrt()).acos()
        require(len(links)==len(incident))
        root=next(iter(links))
        k=root
        for j in range(len(incident)):
            require(k!=root or j==0)
            k=links[k]
        require(k==root)
        require(abs(sum(angles[i,t] for t in incident)-2*A.pi())<A('.001'))
    if reference_only:
        return
    while len(set(groups))>1:
        old=len(set(groups))
        for i in vertices:
            ts=[t for t,f in enumerate(tri) if i in f]
            unknown=[t for t in ts if groups[t]!=main]
            if len(unknown)!=1:
                continue
            t=unknown[0]
            x=sum(angles[i,a] for a in ts)-2*angles[i,t]
            if x>A('8.25')*A(2*len(ts)).sqrt()/10 and 2*A.pi()-x>A('8.25')*A(2*len(ts)).sqrt()/10:
                groups=[main if a==groups[t] else a for a in groups]
        require(len(set(groups))<old,"orientation not resolved")
    print("All 46 orientations agree up to reflection.",flush=True)


def run(label):
    from centers import read
    P,_,_,_,E=read(label)
    print("Reference",label,flush=True)
    stress(P,E)
    orientation(P,E)
    scalars()


if __name__=="__main__":
    for label in ([int(sys.argv[1])] if len(sys.argv)>1 else [0,1,429,6066]):
        run(label)
