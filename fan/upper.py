"""Rigorous exclusion of Delaunay vertex degrees >= 9. Requires python-flint."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb

from flint import arb, ctx
from cover import add, mul, legendre, require, certify

ctx.prec = 100
X, T = [0, 1], [1, 0, Q(-1, 2)]


def row(*values):
    return [Q(x, 10**11) for x in values]


m = row(88746201996, 67098827694, 47563833029, 31408376418, 18741114514,
        9980176125, 4254792940, 1389703693, 73251428, 0, 0, 221612088,
        120878431, 112432182)
e = row(0, -69953412721, -51358569432, -34523403916, -19699712421,
        -8603538140, -2212809666, -140484, 29995058, 0, 0, 267131161,
        167924575, 6903507)
q = row(8263961928, 21658375880, 27526479634, 25372368648, 18054751411,
        9737281092, 3623851543, 701003896)
U, z = Q('243.8127603'), Q('.8973327')
lo, hi = Q('.795'), Q('.87')
s = Q('.581')
BASE = Q('-.901104')
L = 7
# Legendre coefficients of (h-t) q(t), affine in h.
u = [[Q(0), v] for v in q + [Q(0)]]
for j, v in enumerate(q):
    if j:
        u[j-1][0] -= v * Q(j, 2*j+1)
    u[j+1][0] -= v * Q(j+1, 2*j+1)


def scale(a, p):
    return [a * x for x in p]


def shift(p, a, step=1):
    return [step**j * sum(p[i] * comb(i, j) * a**(i-j)
                          for i in range(j, len(p))) for j in range(len(p))]


def B(x):
    return arb(x.numerator) / x.denominator


def check_poly(p, a, b):
    return certify(shift(p, a, b-a))


# F(s) = FN(s)/s. G(s) = GN(s)/s.
FN = add([1], scale(-1, mul(X, legendre(m, T))))
GN = add([1], mul(X, legendre(e, T)))
W, K = scale(-24, u[0]), [Q(0)]
for j in range(1, len(u)):
    W = add(W, scale(-e[j]/m[j], mul(u[j], legendre([0]*j+[1], X))))
    K = add(K, scale(1/m[j], mul(u[j], u[j])))


def setup():
    require(len(e) == len(m) and e[0] == 0 and len(m) > len(u))
    require(min(m[1:len(u)]) > 0)
    require(all(a > 0 or a == v == 0 for a, v in zip(m[1:], e[1:])))
    loss = sum(v*v/(2*a) for a, v in zip(m[1:], e[1:]) if a)
    require(276*m[0]-12*sum(m[1:])-loss+15*z-U > 9*BASE)
    leaves = [check_poly(FN, s, 2), check_poly(add(GN, [0, -z]), Q('.925'), 2),
              check_poly(legendre(q, X), -1, hi)]
    require(shift(W, hi)[0] < 0)

    # Circle and azimuth geometry in degrees.
    rad = arb.pi()/180
    omega = (B(s)/(2*(1-B(lo)**2).sqrt())).asin()
    require(omega > 28*rad and omega < 30*rad)
    p = 1/omega.tan()
    r = 1/(2*omega).tan()
    require(p*r > 1)
    phi = (p/B(lo)).atan()
    require(phi < rad*B(Q('66.6')))
    require(phi - (r/B(lo)).atan() > rad*B(Q('27.5')))
    require(1-s*s/3 < Q('.945')**2)
    require(2*lo*lo-1 > Q('.26'))

    # For rank j in increasing azimuth distance, test the correlation.
    mid = Q('.83')

    def ip(a, b):
        return [Q(0)]+[(k+a*v)*(k+b*v)/m[j]
                       for j, (k, v) in enumerate(u[1:], 1)]

    def proj(a):
        return sum(ip(a, mid))

    require(min(proj(lo), proj(hi)) > 0)
    total = Q(5)
    for rank, count, tmax, cap in [(6, 1, 991, 84), (7, 1, 969, 48), (8, 5, 934, 12)]:
        angle = rad*B((rank*Q('27.5')-2*Q('66.6'))/2)
        require(B(hi**2) + B(1-hi**2)*angle.cos() < B(Q(tmax, 1000)))
        total += count * Q(cap, 100)
        for a, b in combinations_with_replacement((lo, hi), 2):
            upper = Q(cap, 100) * proj(a)*proj(b)/proj(mid)
            poly = add([upper], scale(-1, legendre(ip(a, b), X)))
            leaves.append(check_poly(poly, Q('.26'), Q(tmax, 1000)))
    require(total <= L)
    print('Bernstein intervals', leaves, 'sum', sum(leaves))


zero, one = arb(0), arb(1)
HALF = arb('0.5')
UNIT = arb('0.5 +/- 0.5')
RAD = arb.pi()/180
NU = arb('-.1500607')
CONST = B(BASE) + NU*(arb.pi()*2/9)
MIN = B(s)
# At a knot S, the pair (D, A) adds A * clip(cot(B), -D, D).
# Linear interpolation in S on the multiples of .05. Other knots vanish.
SPLINE = [
    (19, [(15, 453830)]),
    (20, [(15, 29748), (22, 499233), (48, 59276)]),
    (21, [(15, 10544), (22, 136540), (28, 436240)]),
    (22, [(32, 134572), (38, 372529)]),
    (23, [(38, 287413)]),
]
SPLINE = [(arb(i), [(arb(d)/100, arb(a)/10**7) for d, a in row])
          for i, row in SPLINE]
require(all(d > 0 and a >= 0 for _, row in SPLINE for d, a in row))


def series(p, center):
    a = [B(x) for x in shift(p, center)]
    return B(center), a, [v*j for j, v in enumerate(a) if j]


def evaluate(a, x):
    y = a[-1]
    for v in reversed(a[:-1]):
        y = y*x + v
    return y


def value_d(poly, x, interval):
    center, a, da = poly
    return evaluate(a, x-center), evaluate(da, interval-center)


def numerator(p):
    return [series(p, Q(a, 100)) for a in range(55, 126, 10)]


FS, GS = numerator(FN), numerator(GN)
WS, KS = series(W, Q('.83')), series(K, Q('.83'))


def potential(polys, x, interval):
    # Floating point only selects which exact Taylor expansion to evaluate.
    i = max(0, min(len(polys)-1, int(10*float(x)-5)))
    c, a, da = polys[i]
    val = evaluate(a, x-c) / x
    derivative = (evaluate(da, interval-c) - evaluate(a, interval-c)/interval)/interval
    return val, derivative


def reward(h, interval):
    if interval > B(hi):
        return zero, zero
    w, dw = value_d(WS, h, interval)
    k, dk = value_d(KS, h, interval)
    wi = evaluate(WS[1], interval-WS[0]).max(zero)
    ki = evaluate(KS[1], interval-KS[0])
    require(h < B(hi) or h >= B(hi))
    val = w.max(zero)**2/(2*L*k) if h < B(hi) else zero
    derivative = (2*wi*dw - wi*wi*dk/ki)/(2*L*ki)
    if not interval < B(hi):
        derivative = derivative.union(zero)
    return val, derivative


def widths(n):
    return arb('0.075') / n, 48*RAD/n


@lru_cache(None)
def height(n, i):
    dh = widths(n)[0]
    h = B(lo)+(2*i+1)*dh
    H = h+arb(0, dh.upper())
    diam = 2*(1-h*h).sqrt()
    D = 2*(1-H*H).sqrt()
    return h, H, diam, D, -4*H/D, reward(h, H)


@lru_cache(None)
def angle(n, i, rim):
    dt = widths(n)[1]
    width = 2 if rim else 1
    t = RAD*28+(2*i+width)*dt
    T = t+arb(0, (width*dt).upper())
    sn, cs = t.sin_cos()
    S, C = T.sin_cos()
    return sn, cs, S, C


def clipped(v, d):
    return v.min(d).max(-d)


def slope_positive(v):
    return one if v > 0 else (zero if v < 0 else UNIT)


def spline(r, R, w, W):
    """Value, slope in chord and slope in cotangent of the edge multiplier."""
    val = dr = dw = zero
    for i, coeffs in SPLINE:
        x = 20*R-i
        if abs(x) > 1:
            continue
        a = (1-abs(20*r-i)).max(zero)
        A = (1-abs(x)).max(zero)
        slope = (slope_positive(-x) - slope_positive(x))*slope_positive(1-abs(x))*20
        for d, weight in coeffs:
            val += a*weight*clipped(w, d)
            dr += slope*weight*clipped(W, d)
            dw += A*weight*slope_positive(d-abs(W))
    return val, dr, dw


@lru_cache(maxsize=250000)
def part(n, i, j, rim):
    """Center value and enclosures for slopes in h and angle."""
    h, H, diam, D, dD, _ = height(n, i)
    sn, cs, S, C = angle(n, j, rim)
    chord, R = diam*sn, D*S
    if R < MIN:
        return None
    if rim:
        val, dr = potential(FS, chord, R)
        return val, dr*dD*S, dr*D*C
    g, dg = potential(GS, chord, R)
    ct, CT = cs/sn, C/S
    a, dr, dw = spline(chord, R, ct, CT)
    phi = (ct/h).atan()
    u = NU/(C*C+H*H*S*S)
    slope = dg/2-dr
    return (g/2-a-NU*phi, slope*dD*S+u*C*S, slope*D*C+dw/(S*S)+u*H)


def check_box(n, i, j, k):
    # Angles B,C use intervals j,k. Their sum determines opposite angle A.
    a = n-j-k-2
    if a+2 <= 0 or a >= n or j > k:
        return 0
    F = part(n, i, a, True)
    if F is None:
        return 0
    G = part(n, i, j, False)
    if G is None:
        return 0
    H = part(n, i, k, False)
    if H is None:
        return 0
    v, dv = height(n, i)[5]
    cen = CONST+v+F[0]+G[0]+H[0]
    dh, dt = widths(n)
    loss = dh*abs(dv+F[1]+G[1]+H[1]) + dt*(abs(G[2]-F[2])+abs(H[2]-F[2]))
    if cen > loss:
        return 1
    if n >= 2**16:
        raise ArithmeticError((n, i, j, k, cen, loss))
    return sum(check_box(2*n, 2*i+b, 2*j+c, 2*k+d)
               for b in (0, 1) for c in (0, 1) for d in (0, 1))


def verify():
    setup()
    require(-B(BASE)-B(z)-NU*(arb.pi()*2/9) > 0)
    n = 16
    count = sum(check_box(n, i, j, k) for i in range(n)
                for j in range(n) for k in range(j, n))
    print('Triangle intervals', count, 'degree at most 8')


if __name__ == '__main__':
    verify()
