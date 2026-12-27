#!/usr/bin/env python3
"""Edge-only stopping criterion for the candidate hull. See EDGES.md."""
from fractions import Fraction as F
from check import HERE, I, S, D, V, dot, sub, cross, frac, positive, require, read_center


def separation():
    """Exact Hermite interpolation in the degree-seven Legendre basis."""
    M = []
    for r in map(F, ['1.94', '1.70', '1.29', '.75']):
        x = 1-r*r/2
        p, d = [F(1), x], [F(0), F(1)]
        for k in range(1, 7):
            p.append(((2*k+1)*x*p[k]-k*p[k-1])/(k+1))
            d.append(((2*k+1)*(p[k]+x*d[k])-k*d[k-1])/(k+1))
        M.extend([p+[1/r], d+[1/r**3]])
    for i in range(8):
        M[i] = [x/M[i][i] for x in M[i]]
        for j in range(8):
            if i != j:
                M[j] = [x-M[j][i]*y for x,y in zip(M[j],M[i])]
    b = [row[-1] for row in M]
    require(min(b) > 0 and sum(b) < F('2.7'))
    require((625*b[0]-25*sum(b))/2 > F('243.5'))


def positive_integer(A):
    # Fraction-free elimination. The diagonal pivots are leading principal minors.
    prev = 1
    for k in range(len(A)):
        pivot = A[k][k]
        require(pivot > 0)
        for i in range(k+1, len(A)):
            for j in range(k+1, i+1):
                n = pivot*A[i][j] - A[i][k]*A[j][k]
                A[i][j], rem = divmod(n, prev)
                require(rem == 0)
        prev = pivot


def corner(p, i, j, k):
    """Angle derivative test and coordinates in the positive edge frame."""
    h = I(-S//100, S//100)
    a,b,c = dot(p[i],p[j]), dot(p[i],p[k]), dot(p[j],p[k])
    u,v,w = a+h,b+h,c+h
    det = 1-a*a-b*b-c*c+2*a*b*c
    # Mean value extension of the three-by-three Gram determinant.
    det += 2*(h*(v*w-u)+h*(u*w-v)+h*(u*v-w))
    x = (v-u*w)*(1-u*u).inv()
    y = (u-v*w)*(1-v*v).inv()
    require(det.lo > 0 and (x*x+y*y+1).hi < 16*det.lo)
    inv = (1-u*u).sqrt().inv()
    return [v, (w-u*v)*inv, det.sqrt()*inv]


def main():
    separation()
    p, t, _ = read_center()
    faces = [list(map(int, row.split())) for row in (HERE/'faces.txt').read_text().splitlines()]
    tri = [f for f in faces if len(f) == 3]
    edges = sorted({tuple(sorted((i, j))) for f in faces for i,j in zip(f, f[1:]+f[:1])})
    require(len(edges) == 68 and len(tri) == 44)
    arc = {e: k for k, e in enumerate(edges + [(j,i) for i,j in edges])}
    for i in V:
        require(5 <= sum(i in e for e in edges) <= 6)

    # Matrix of 10 times the weighted arc Laplacian minus I plus all-ones.
    lap = [[1-int(i == j) for j in arc] for i in arc]
    def link(a, b, weight):
        i,j = arc[a], arc[b]
        lap[i][i] += 10*weight
        lap[j][j] += 10*weight
        lap[i][j] -= 10*weight
        lap[j][i] -= 10*weight

    rotations = [cross(p[a//2], t[a]) for a in range(D)]
    H = [[dot(x,y) for y in rotations] for x in rotations]
    h = I(-S//100, S//100)
    groups = list(range(len(tri)))
    for i,j in edges:
        adj = [a for a,f in enumerate(tri) if i in f and j in f]
        require(1 <= len(adj) <= 2)
        if len(adj) == 2:
            a,b = adj
            k,l = [next(v for v in tri[n] if v not in (i,j)) for n in adj]
            require(k != l)
            delta = sub(corner(p,i,j,k), corner(p,i,j,l))
            if 100*dot(delta,delta).hi < 9*S:
                groups = [groups[a] if g == groups[b] else g for g in groups]
        link((i,j), (j,i), 3)
        c = dot(p[i],p[j])
        require(100*c.absmax() < 78*S)
        require(1000**2*(2-2*c).hi < 912**2*S)
        require(3*(1-(c+h)*(c+h)).lo > S)
        row = {a:dot(t[a],p[j if a//2 == i else i])
               for a in (2*i, 2*i+1, 2*j, 2*j+1)}
        for a,x in row.items():
            for b,y in row.items():
                H[a][b] += x*y
    require(len(set(groups)) == 1)
    print("Separation > 0.30 below E = 243.813. Triangle orientations propagate.")
    for i in range(D):
        H[i][i] -= frac(27,100)
    positive(H)
    print("Edge Jacobian squared on horizontal space > 0.27 I.")

    for f in tri:
        for a in range(3):
            i,j,k = f[a],f[a-1],f[a-2]
            link((i,j), (i,k), 1)
            corner(p,i,j,k)
    positive_integer(lap)
    print("Corner gradient squared < 16. Weighted arc Laplacian gap > 0.10.")
    print("Squared dot error <= 0.00009 on the 68 edges suffices for energy exclusion.")


if __name__ == "__main__":
    main()
