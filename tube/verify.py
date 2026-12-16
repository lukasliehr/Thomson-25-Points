"""Stationary aggregate-error certificates. See README.md."""
from geometry import A, Mat, central, positive, dot, edges, require, eye, vertices
from centers import read
from kernel import numeric, midmat, norm, pairs
from lift import quadratic_rows, ij, idx, N, K, J
import numpy as np
import time,sys


def tick(text):
    print(text,'CPU seconds',round(time.process_time(),2),flush=True)


def basis(P,T,R,D,edges):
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
    # Replace the chord Jacobian by that of the edge inner products.
    for k,(i,j) in enumerate(edges):
        c=dot(P[i],P[j])
        require(abs(c)<A('.78') and 1-c*c<A('.87')**2)
        for a in J:
            D[k,a]=-D[k,a]*(2-2*c).sqrt()
    G=D.transpose()*D+R*R.transpose()
    U=np.linalg.inv(np.linalg.cholesky(numeric(G)))
    values,B=np.linalg.eigh(U@numeric(H)@U.T)
    V=midmat((U.T@B)*1.000001)
    L=[A(float(x))-A('.000001') for x in values]
    h=V.transpose()*H*V
    for i in J:
        h[i,i]-=L[i]
    positive(h)
    positive(V.transpose()*G*V-eye(N))

    return V,L


def directions(V,L,fine):
    # On the cone this change of variable preserves the kappa bound.
    B=Mat(N,N)
    for i in J:
        a=(A('-.25') if i==0 else L[i])
        B[i,i]=1/(1+(A('.8')*a if fine else A(0))).sqrt()
    return V*B


def metric(P,T,D,W,fine,edges,*,exterior=False):
    norm(W,'1.914' if exterior else ('1.34' if fine else '1.88'))
    # Symmetric tensor for <Dt,Z(t)> in t=W y.
    w=W.tolist()
    U=[Mat(T[2*i:2*i+2]).transpose()*Mat(w[2*i:2*i+2]) for i in vertices]
    S=[u.transpose()*u for u in U]
    rows=[]
    for i,j in edges:
        c=dot(P[i],P[j])
        M=U[i].transpose()*U[j]
        Q=(M+M.transpose()-c*(S[i]+S[j]))/2
        rows.append([Q[a,b] for a,b in ij])
    raw=(D*W).transpose()*Mat(rows)
    full=Mat([[ (raw[i,idx[j,k]]+raw[j,idx[i,k]]+raw[k,idx[i,j]])/3
                 for j in J for k in J] for i in J])
    norm(full,'.916' if exterior else ('.19' if fine else '.91'))


def contract(fine):
    require(A('.89')*A(6).sqrt()<A('2.2'))
    require(A('.87')/A(8).sqrt()<A('.31'))
    require(A('.78')*A(6).sqrt()/8<A('.24'))
    if fine:
        k,sigma,ratio,op=map(A,['.118','.19','1.37','1.34'])
        d=ratio*k
        initial=A('1.94')*k
        steps=['.106','.104']
    else:
        d=initial=A('.48')
        k=A('.1')+A('2.2')*d*d
        sigma,ratio,op=map(A,['.91','1.94','1.88'])
        steps=['.20','.15','.13','.121','.118']
    require(op/(1-initial**2/4).sqrt()<ratio)
    for s in map(A,steps):
        for z in [s,k]:
            require(A('.1')+sigma*z**2+A('.31')*d**3+A('.24')*d**4<z)
        k=s
        d=ratio*k
    return k


def square_test(C,lhs,rhs,M,fine,radius):
    # Quadratic plus cubic split. In the first two modes reserve a larger
    # share of the quadratic for absorbing the quartic.
    gamma=[]
    for i in J:
        require(M[i]>A('.002'))
        mu=M[i]*(A('.04') if i<2 else A('.455' if fine else '.37'))
        gamma.append(M[i]*A('.49999')-mu)
        row=[]
        for h,(j,k) in enumerate(ij):
            a=C[i,h]+C[j,idx[i,k]]+C[k,idx[i,j]]
            row.append(a*M[i]/(M[i]+M[j]+M[k]))
        lhs.append(row)
        rhs.append([-v/(4*mu) for v in row])
    X=Mat(lhs).transpose()
    lhs.clear()
    Y=Mat(rhs)
    rhs.clear()
    B=X*Y
    del X,Y
    B=(B+B.transpose())/2
    tick('Formed quartic')
    out=Mat(K,K)
    for h,(i,j) in enumerate(ij):
        for g in range(h+1):
            k,l=ij[g]
            v=B[h,g]+B[idx[i,k],idx[j,l]]+B[idx[i,l],idx[j,k]]
            if (i<2)+(j<2)+(k<2)+(l<2)==2:
                v=v/2 if i<2 and j>=2 else A(0)
            else:
                v=v/3
            out[h,g]=v
            out[g,h]=v
        out[h,h]+= (gamma[i] if i==j else (gamma[i]+gamma[j])/4)/(radius*radius)
    del B
    positive(out)


def run(label):
    P,T,R,D,edges=read(label)
    V,L=basis(P,T,R,D,edges)
    paired=label in (0,1)
    if paired:
        require(all(x>0 for x in L[1:]))
    for fine in ([False,True] if paired else [False]):
        W=directions(V,L,fine)
        metric(P,T,D,W,fine,edges)
        radius=contract(fine)
        tick(f'Center {label}, kappa < {radius}')
        origin,credit={0:('0','0'),1:('243.81286697','.000211'),
                       429:('243.81370280','.00187'),6066:('243.81537101','.00517')}[label]
        xi=A(credit)/(radius**2)
        if label:
            require(A(origin)-A('1e-9')*A('.48')-xi*radius**2/2>A('243.812760299'))
        M=[]
        for i in J:
            penalty=A(0) if fine or not paired else A('.085')*(A('.25') if i==0 else -L[i])
            M.append(A('.6')*L[i]+xi+penalty)
        # The reused pair routine works at radius .14, hence the rescaling.
        args=quadratic_rows(P,T,V,W*(radius/A('.14')),True)
        square_test(*args,M,fine,radius)
        tick('Verified final lower bound' if fine or not paired else 'Verified cone restriction')


if __name__=='__main__':
    for label in ([int(sys.argv[1])] if len(sys.argv)>1 else [0,1,429,6066]):
        run(label)
