"""Interval verification of a quartic lower bound in the 430 box."""
from kernel import *
import time
N=50
J=range(N)
ij=[(i,j) for i in J for j in range(i,N)]
K=len(ij)
idx={(i,j):k for k,(i,j) in enumerate(ij)}
idx.update({(j,i):k for k,(i,j) in enumerate(ij)})
def progress(message):
    print(message,round(time.process_time(),2),flush=True)

def basis(P,T,R,D,label,stationary):
    H=R*R.transpose()
    for i,j in pairs:
        c=dot(P[i],P[j])
        w=1/(2-2*c).sqrt()
        ids=[2*i,2*i+1,2*j,2*j+1]
        l={a:dot(T[a],P[j if a//2==i else i]) for a in ids}
        for a in ids:
            for b in ids:
                h=-c*int(a==b) if a//2==b//2 else dot(T[a],T[b])
                H[a,b]+=w**3*h+3*w**5*l[a]*l[b]
    G=D.transpose()*D+R*R.transpose()
    if stationary:
        H*=A('.6')
    if label:
        H+=G*A('.01078' if stationary else '.0215')
    h0=np.linalg.inv(np.linalg.cholesky(numeric(G)))
    values,U=np.linalg.eigh(h0@numeric(H)@h0.T)
    columns=h0.T@U
    V=midmat(columns)
    norm(V,'1.4')
    L=[A(float(x)) for x in values]
    require(all(x>A('.002' if stationary else '.006') for x in L))
    h=V.transpose()*H*V
    for i in J:
        h[i,i]-=L[i]*A('.99999')
    positive(h)
    positive(V.transpose()*G*V-eye(N)*A('.99999'))
    return V,L

def upper(M):
    b=A(float(np.linalg.norm(numeric(M),ord=2)))+A('.00001')
    positive(eye(M.nrows())*(b*b)-M*M.transpose())
    return b

def block(P,T,V,i):
    v=V.tolist()
    rows=[v[2*i],v[2*i+1]]
    return Mat([T[2*i],T[2*i+1]]).transpose()*Mat(rows)

def lift(M):
    return [M[a,b] for a,b in ij]

def tail(X,Y,r,stationary):
    radius=A('.14' if stationary else '.097')
    x=upper(X)*radius/r
    y=upper(Y)*radius/r.sqrt()
    if stationary:
        require(x<A('.3') and y<A('.2') and r*y*y<A('.06'))
        m=1/(1-x)
        h=(1-(1-r*y*y).sqrt())/r
        dh=y*y/(1-r*y*y).sqrt()
        k=1/(1-x-h)
        # Exact tail of G through (degree/5 - 1), via t d/dt at t=1.
        a=x*x*m*m/5
        b=x*x*(5-3*x)*m**3/10
        # The y^4 coefficient before differentiation simplifies to
        # (G-m-y^2 m^2/2)/y^4 - 1/4 - r/8.
        c0=(k-m-y*y*m*m/2)/y**4
        c1=((x+dh)*k*k-x*m*m-y*y*m**3)/y**4
        c=(c1-5*c0+A('.25')+r/8)/5
        require(c>0)
        return a,b,c
    require(x<A('.2') and y<A('.15') and r*y*y<A('.03'))
    m=1/(1-x)
    a=x*m
    b=x*(4-3*x)*m*m/2
    c=(r*x*(2-x)*m*m/8+A('.26')*y*y*m*m+(m**3-1)/4+
       A('.27')*y*y*m**3+A('.14')*y*y*m**3/(1-x-A('.51')*y*y))
    return a,b,c

def quadratic_rows(P,T,V,inv,stationary):
    g=A('.2' if stationary else 1)
    U=[block(P,T,V,i) for i in vertices]
    B=[block(P,T,inv,i) for i in vertices]
    s=[u.transpose()*u for u in U]
    S1=[lift(v) for v in s]
    S2=[[A(0) for _ in ij] for i in vertices]
    rhs=[]
    lhs=[]
    c1=[]
    c2=[]
    for i,j in pairs:
        c=dot(P[i],P[j])
        r=(2-2*c).sqrt()
        a,b,d=tail(B[i]-B[j],Mat(B[i].tolist()+B[j].tolist()),r,stationary)
        vi=Mat([P[j]])*U[i]
        vj=Mat([P[i]])*U[j]
        l=vi+vj
        l2=l.transpose()*l
        m=(U[i].transpose()*U[j]+U[j].transpose()*U[i])/2
        n=s[i]+s[j]
        z=m-n*(c/2)
        diff=n-2*m
        # The cubic is represented as sum of linear form times quadratic.
        c1.extend([(vi*(-1/(2*r**3))).entries(), (vj*(-1/(2*r**3))).entries(),l.entries()])
        c2.extend([S1[j],S1[i],lift(z*(3/r**5)+l2*(5/(2*r**7)))])
        # Each pair contributes three products and two site-square terms.
        lhs.extend([lift(z),lift(l2),lift(diff)])
        rhs.extend([lift(g*(z*(3/(2*r**5))+l2*(A('7.5')/r**7))),
                    lift(g*l2*(A('4.375')/r**9)), lift(-diff*(a/r**5)-n*(b/r**4))])
        for h,k,v in [(i,j,vj),(j,i,vi)]:
            W=-(s[h]-s[k])*(g*c/(8*r**3))-(l.transpose()*v+v.transpose()*l)*(g*3/(4*r**5))-n*(d/r**3)
            S2[h]=[x+y for x,y in zip(S2[h],lift(W))]
    return (Mat(c1).transpose()*Mat(c2))*A('.4' if stationary else 1),lhs+S1,rhs+S2

def domain(D,V,label,stationary):
    J0=D*V
    r=A('.027' if stationary else '.0165')
    omegas=[]
    for w in [[84,6,6,2,2],[24,32,32,6,6]]:
        M=Mat(N,N)
        for e,b in zip(SELECTED[label],w):
            row=Mat([[J0[e,j] for j in J]])
            M+=row.transpose()*row*b
        omegas.append(M/(100*r*r))
    omegas.extend([eye(N)/A('.14001' if stationary else '.09701')**2]*(N-2))
    return omegas

def assemble(C,lhs,rhs,L,D,V,label,stationary):
    gamma=[]
    for i in J:
        mu=L[i]*(A('.04') if i<2 else A('.39' if stationary else '.365'))
        gamma.append(L[i]*A('.49999')-mu)
        row=[]
        for h,(j,k) in enumerate(ij):
            a=C[i,h]+C[j,idx[i,k]]+C[k,idx[i,j]]
            row.append(a*L[i]/(L[i]+L[j]+L[k]))
        lhs.append(row)
        rhs.append([-v/(4*mu) for v in row])
    progress('Building the Gram matrix')
    U=Mat(lhs).transpose()
    lhs.clear()
    W=Mat(rhs)
    rhs.clear()
    B=U*W
    del U,W
    M=(B+B.transpose())/2
    del B
    progress('Symmetrizing the quartic')
    out=Mat(K,K)
    for h,(i,j) in enumerate(ij):
        for g in range(h+1):
            k,l=ij[g]
            v=M[h,g]+M[idx[i,k],idx[j,l]]+M[idx[i,l],idx[j,k]]
            if (i<2)+(j<2)+(k<2)+(l<2)==2:
                v=v/2 if i<2 and j>=2 else A(0)
            else:
                v=v/3
            out[h,g]=v
            out[g,h]=v
    del M
    O=domain(D,V,label,stationary)
    for i in J:
        for j in J:
            for k in J:
                a,b=idx[i,j],idx[i,k]
                out[a,b]+=gamma[i]*O[i][j,k]/((2-int(i==j))*(2-int(i==k)))
    return out

def run(label=0,stationary=False):
    P,T,R,D,inv=central(label)
    V,L=basis(P,T,R,D,label,stationary)
    progress('Computing the pair contributions')
    C,U,W=quadratic_rows(P,T,V,inv,stationary)
    M=assemble(C,U,W,L,D,V,label,stationary)
    progress('Verifying positivity')
    positive(M)
    if label and stationary:
        require(A('243.81286697')-A('1e-9')*A('.195')-A('.00539')*A('.14')**2>A('243.8127613'))
    elif label:
        require(A('243.81286697')-A('1e-9')*A('.135')-A('.01075')*A('.097')**2>A('243.8127658'))
    progress('Certified quartic energy lower bound in 430 box '+str(label))

if __name__=='__main__':
    run(0)
    run(1)
