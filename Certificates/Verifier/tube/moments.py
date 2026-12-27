"""Centroid and inertia bounds for any competitive critical point, using rationals."""
from fractions import Fraction as F


def require(ok):
    if not ok:
        raise ArithmeticError("moment test failed")


def legendre(x):
    p, d = [F(1), x], [F(0), F(1)]
    for k in range(1, 8):
        p.append(((2*k+1)*x*p[k]-k*p[k-1])/(k+1))
        d.append(((2*k+1)*(p[k]+x*d[k])-k*d[k-1])/(k+1))
    return p,d


def solve(M):
    for i in range(len(M)):
        M[i] = [a/M[i][i] for a in M[i]]
        for j in range(len(M)):
            if i != j:
                M[j] = [x-M[j][i]*y for x,y in zip(M[j],M[i])]
    return [row[-1] for row in M]


def run():
    roots = list(map(F,['1.9421','1.7008','1.2906','.7477']))
    M = []
    for r in roots:
        p,d=legendre(1-r*r/2)
        M.extend([p[:8]+[1/r], d[:8]+[1/r**3]])
    b=solve(M)
    require(min(b)>0)
    require(2*F('243.812760299')-625*b[0]+25*sum(b)<F('.479'))
    require(25*b[0]-sum(b)>F('19.48'))
    require(b[1]>F('.67') and b[2]>F('.478'))
    require(F('.479')/b[2]*2/3<(F(25,3)-F('7.5'))**2)
    require(F('19.48')+F('.67')*F('7.5')>F('24.5'))

    def remainder_at(r):
        p,_=legendre(1-r*r/2)
        h=F(5)
        for t in roots:
            h*=1-r*r/(t*t)
        g=sum(x*y for x,y in zip(p,b))
        return 1-r*(g+F('.0024')*h*h)
    # The numerator has the four known double roots. Its quotient has degree <= 9.
    M=[]
    for i in range(10):
        r=F(i,3)
        f=remainder_at(r)
        for t in roots:
            f/= (r-t)**2
        M.append([r**k for k in range(10)]+[f])
    q=solve(M)
    require(min(q[:5])>0 and max(q[5:])<0 and sum(x*2**i for i,x in enumerate(q))>0)

    M=[]
    for i in range(9):
        x=F(i-4,4)
        h=F(5)
        for t in roots:
            h*=1-2*(1-x)/(t*t)
        M.append(legendre(x)[0]+[F('.0024')*h*h])
    c=solve(M)
    require(min(c)>0 and 625*c[0]>=25*sum(c))
    a=[F(0)]*9
    for k in range(2,8):
        a[k-1]+=k*b[k]/(2*k+1)
        a[k+1]+=(k+1)*b[k]/(2*k+1)
    require(all(x<F('2.1')*y for x,y in zip(a,b+[c[8]])))
    require(F('.479')*(1+F('2.1')/4)<F('.03')*F('24.5'))
    print("Centroid norm < 0.0012 and unnormalized quadrupole error < 5/6.")


if __name__=='__main__':
    run()
