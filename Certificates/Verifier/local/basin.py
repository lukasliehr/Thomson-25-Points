#!/usr/bin/env python3
"""Optional interval certificate for the larger energy basin. See BASIN.md."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations
from check import (HERE, I, S, D, V, dot, frac, positive, require, read_center,
                   derivatives, sub)

J = range(D)
K = range(4)
half = frac(1, 2)


def matrix(n=D):
    return [[I(0)]*n for _ in range(n)]


def combine(A, B, k=1):
    return [[x+k*y for x, y in zip(a, b)] for a, b in zip(A, B)]


def shift(A, k):
    return [[x+(k if i == j else 0) for j, x in enumerate(row)]
            for i, row in enumerate(A)]


def below(A, k):
    positive(shift([[-x for x in row] for row in A], k))


def columns(A):
    return list(zip(*A))


def mv(A, v):
    return [dot(row, v) for row in A]


def gram(rows):
    return [[dot(a, b) for b in rows] for a in rows]


def vec(*terms):
    return [sum(c*v[i] for c, v in terms) for i in J]


def inverse(A):
    M = [row+tail for row, tail in zip(A, shift(matrix(), I(S)))]
    for k in J:
        pivot = M[k][k].inv()
        M[k] = [v*pivot for v in M[k]]
        for j in J:
            if k != j:
                M[j] = [x-M[j][k]*y for x, y in zip(M[j], M[k])]
    return [row[D:] for row in M]


def dual_bound(A, rows, b):
    # Schur complement with lower-right block b^2 I.
    tail = shift(matrix(len(rows)), b*b)
    positive([row+list(r) for row, r in zip(A, columns(rows))]
             + [row+r for row, r in zip(rows, tail)])


def basis(p, H, mirror):
    positive(shift(gram(columns(p)), -frac(831, 100)))
    B = [[frac(int(v), 10**13) for v in row.split()]
         for row in (HERE/'modes.txt').read_text().splitlines()]
    require(len(B) == D and all(len(row) == 2 for row in B))
    modes = columns(B)
    for b, lam in zip(modes, [8808679, 57182419]):
        for i in V:
            j = mirror[i]
            require((b[2*i]+b[2*j]).absmax() == 0)
            require((b[2*i+1]-b[2*j+1]).absmax() == 0)
        e = vec((1, mv(H, b)), (-frac(lam, 10**9), b))
        require(dot(e, e).hi*10**16 < S)
    for row in shift(gram(modes), -1):
        require(all(a.absmax()*10**10 < S for a in row))
    A = combine(H, gram(B), 100)
    positive(shift(A, -frac(69, 100)))
    return modes, A


def tensors(p, t, modes, A):
    # C[k][(a,b)] is the symmetric cubic coefficient C[k,a,b].
    C = [{} for k in J]
    f, g = modes
    dirs = (f, g, vec((1,f),(1,g)), sub(f,g))
    # Gradients of the homogeneous quartic, at four weak directions.
    G4 = [[I(0)]*D for d in dirs]
    Ai = inverse(A)
    agg = [matrix(), matrix()]
    lift = [matrix(3), matrix(3)]
    for i, j in combinations(V, 2):
        ix = [2*i, 2*i+1, 2*j, 2*j+1]
        c = dot(p[i], p[j])
        w = (2-2*c).sqrt().inv()
        w3 = w*w*w
        w5 = w3*w*w
        w7 = w5*w*w
        w9 = w7*w*w
        L = [dot(t[a], p[j if a//2 == i else i]) for a in ix]
        Z = [[-c*half if a == b else
              half*dot(t[ix[a]], t[ix[b]]) if a//2 != b//2 else I(0)
              for b in K] for a in K]
        for a,b,e in combinations_with_replacement(K, 3):
            W = sum(L[z] for x,y,z in [(a,b,e),(b,e,a),(e,a,b)]
                    if x == y and x//2 != z//2)
            v = (-frac(1,6)*w3*W +
                 w5*(Z[a][b]*L[e]+Z[b][e]*L[a]+Z[e][a]*L[b]) +
                 frac(5,2)*w7*L[a]*L[b]*L[e])
            for k, l, m in set(permutations((ix[a],ix[b],ix[e]))):
                C[k][l,m] = C[k].get((l,m), I(0))+v
        for d, G in zip(dirs, G4):
            y = [d[a] for a in ix]
            s = [dot(y[:2],y[:2]), dot(y[2:],y[2:])]
            h = [dot(L[:2],y[:2]), dot(L[2:],y[2:])]
            l = h[0]+h[1]
            zy = mv(Z, y)
            z = dot(zy, y)
            wj = -half*(h[0]*s[1]+h[1]*s[0])
            dl = 3*w5*wj+15*w7*l*z+frac(35,2)*w9*l*l*l
            dz = 3*w5*z+frac(15,2)*w7*l*l
            for a in K:
                b = a//2
                dw = -half*L[a]*s[1-b]-y[a]*h[1-b]
                du = -half*c*(s[b]-s[1-b])*y[a]
                G[ix[a]] += w3*du+dl*L[a]+2*dz*zy[a]+3*w5*l*dw

        Delta = columns([t[ix[a]] if a < 2 else [-v for v in t[ix[a]]] for a in K])
        inv = [[Ai[a][b] for b in ix] for a in ix]
        ident = shift(matrix(4), I(S))
        for k, M, beta, power in [(0,Delta,frac(86,100),w5),(1,ident,frac(54,100),w3)]:
            # ||M z||^2 <= beta z^T A z by the local principal block of A^-1.
            below([[dot(a, mv(inv,b)) for b in M] for a in M], beta)
            T = gram(columns(M))
            for a in K:
                for b in K:
                    agg[k][ix[a]][ix[b]] += power*T[a][b]
            r1,r2 = (mv(M,[d[a] for a in ix]) for d in modes)
            v = [dot(r1,r1), I(2*S).sqrt()*dot(r1,r2), dot(r2,r2)]
            for a in range(3):
                for b in range(3):
                    lift[k][a][b] += power*v[a]*v[b]
    below(agg[0],43)
    below(agg[1],20)
    below(lift[0], frac(17**4,10**4))
    below(lift[1], frac(141**4,100**4))
    return C, G4


def cubic(C, A, modes):
    B = [matrix(),matrix()]
    L = matrix()
    for k, sparse in enumerate(C):
        for (i,j), v in sparse.items():
            for d, M in zip(modes, B):
                M[i][j] += 3*d[k]*v
        for j in range(k+1):
            L[k][j] = L[j][k] = sum(v*C[j][ab] for ab,v in sparse.items() if ab in C[j])
    positive(combine([[(frac(21,2)*frac(21,2))*v for v in row] for row in A], L, -1))
    for M, b in zip(B, [frac(19,10),frac(22,10)]):
        for s in [-1,1]:
            positive(combine([[b*v for v in row] for row in A],M,s))
    a, b = modes
    dual_bound(A, [mv(B[0],a), vec((I(2*S).sqrt(),mv(B[0],b))), mv(B[1],b)], 2)


def quartic(G4, A, modes):
    a,b = modes
    f,g,p,m = G4
    h = frac(1,3).sqrt()
    dual_bound(A, [f, vec((h*half,p),(-h*half,m),(-h,g)),
                      vec((h*half,p),(h*half,m),(-h,f)), g], 3)
    r = dot(a,f)*frac(1,4)
    s = dot(b,f)
    v = dot(a,g)
    w = dot(b,g)*frac(1,4)
    u = dot(vec((1,a),(1,b)),p)*frac(1,4)-r-s-v-w
    # Positive matrix for the binary quartic on (h1^2, h1 h2, h2^2).
    positive([[r,s*half,I(0)],[s*half,u,v*half],[I(0),v*half,w]])


def scalars():
    # Rational checks for the majorant and final scalar inequalities in BASIN.md.
    rho = F('.021')
    x, y = F('.044'), F('.026')
    require(2*rho*rho < (x*F('.677'))**2 and rho*rho < y*y*F('.677'))
    m = 1/(1-x)
    require(F('.25')/(1-rho*rho) < F('.251'))
    require(F('.25')+F('.251')*y*y < F('.251'))
    require(F('.5')+F('.251')*y*y < F('.501'))
    require(F('.251')*F('1.001') < F('.252') and F('.501')**3 < F('.126'))
    tail = (x*m*m/2 + F('.251')*y*y*m*m + 3*x*m**3/4 +
            F('.252')*y*y*m**3 + F('.126')*y*y*m**3/(1-x-F('.501')*y*y))
    require(x*m < F('.05') and 2*x*m*m < F('.10') and tail < F('.07'))
    require(43*F('.86') < F('2.5')**4 and 20*F('.54') < F('1.9')**4)
    require(F('1.9')**2+F('2.2')**2 < 9)
    X,Y = (F('1.70'), F('2.50')), (F('1.41'), F('1.90'))
    coeff = [F(0)]*5
    for factors, k, error in [(4*[X], 1, F('.05')), (2*[X,Y], F('1.5'), F('.10')),
                               (4*[Y], F('.5'), F('.07'))]:
        for mask in range(16):
            j = bin(mask).count("1")
            w = error + (k if j >= 2 else 0)
            for i, pair in enumerate(factors):
                w *= pair[(mask>>i)&1]
            coeff[j] += w
    require(all(v < b for v,b in zip(coeff, [F('1.27'), F('7.2'), 248, 237, 85])))
    h, k, s = F('.83'), F('.91'), F('.02101')
    require(k*k < h and h*h < F('.69') and rho < F('.99999')*s)
    require(F('.004399')-s*s*F('1.27') > F('.0038'))
    require(2*s + (3+F('7.2')/k)*s*s < F('.047'))
    require(F('.047')**2 < 4*F('.0037')*F('.15'))
    g = F('.49999')-s*(3*F('.8')+F('10.5')*F('.6')/h)/2
    require(g-s*3/F('1.6')-s*s*248/h-F('.15') > F('.07'))
    require(g-s*F('10.5')/(h*F('1.2'))-s*s*85 > F('.13'))
    require(s*s*237/k < F('.12'))
    require(F('4.076')**2 < 2*F('8.31'))
    require(2*F('.0036') < ((F('4.076')-rho)*rho)**2)


def main():
    p, t, mirror = read_center()
    _, g, H = derivatives(p, t)
    require(sum(v.absmax()**2 for v in g)*10**114 < S*S)
    modes, A = basis(p, H, mirror)
    print("Center Gram bound and soft modes verified.")
    C, G4 = tensors(p, t, modes, A)
    print("Fourth-moment bounds verified.")
    cubic(C,A,modes)
    quartic(G4,A,modes)
    print("Cubic and quartic projections verified.")
    scalars()
    print("Energy exclusion up to d = 0.021 or upper-triangular Gram error squared = 0.0036.")


if __name__ == "__main__":
    main()
