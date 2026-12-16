"""Two-dimensional interval check and the rational unique-neighbor comparison."""
from fractions import Fraction
from flint import fmpq as Q, arb, ctx

ctx.prec = 80



def decimal(v):
    return Q(str(Fraction(v)))


m = decimal(".3408")
n = decimal(".8556")
dmax = decimal("1.44")
smin = decimal(".97")
A = decimal("1.083")
tmax = decimal("1.11")


def need(ok):
    if not ok:
        raise ArithmeticError("certificate failed")


def visit(xlo, xhi, slo, shi, depth=0):
    # x+s <= dmax. Always test w, k at D=dmax.
    if xlo + slo > dmax:
        return 1
    xhi = min(xhi, dmax - slo)
    shi = min(shi, dmax - xlo)
    x = arb((xlo + xhi) / 2, (xhi - xlo) / 2)
    s = arb((slo + shi) / 2, (shi - slo) / 2)
    p = (1 - s / 4).sqrt()
    q = s.sqrt() / 2
    u = (4 - x - dmax) / (4 * p)
    v = (x - dmax) / (4 * q)
    k = (dmax - x - s) / (4 * q)
    W = 1 - u * u - v * v
    if W > 0 and W.sqrt() > k * ((s - m) / m).sqrt() and (u + p) > k * arb((4 - m) / m).sqrt():
        # If s < smin, contradiction requires only ell >= 2m.
        # If x+ell >= A, it also gives ell >= A-x.
        ell = 2 * m if slo < smin else max(2 * m, A - xhi)
        C = 1 - (4 - ell) ** 2 / (16 * p * p) - (ell - 2 * m) ** 2 / (4 * s)
        if C > 0 and s > ell:
            alpha = (s - ell) / (4 * p * C.sqrt())
            if W.sqrt() > (u + p) * alpha + k * ((s - m + (4 - m) * alpha * alpha) / m).sqrt():
                return 1
    need(depth < 50)
    if xhi - xlo > shi - slo:
        mid = (xlo + xhi) / 2
        return visit(xlo, mid, slo, shi, depth + 1) + visit(mid, xhi, slo, shi, depth + 1)
    mid = (slo + shi) / 2
    return visit(xlo, xhi, slo, mid, depth + 1) + visit(xlo, xhi, mid, shi, depth + 1)


def verify():
    unique_common()
    need(1 - dmax / 4 > 0 and 1 - (dmax - m) / 4 > (1 - m / 2) ** 2)
    need(dmax < 2 * n and dmax - 2 * m < n and dmax - m < 2)
    # Derivative in ell positive on [2m,s], as s<2.
    need((dmax - m - 2 * m) / (2 * n) < Q(1, 2))
    need(dmax - m + (dmax - m - smin) * ((A - m) ** 2 - 4 * m * m) / (4 * m * smin) < tmax)
    need(smin + 3 * m - A > decimal(".90") and smin + m > decimal("1.31"))
    print("geometry leaves", visit(m, dmax - n, n, smin) + visit(m, dmax - n, smin, dmax - m))


def unique_common():
    S = decimal(".88")
    H = n + m - S
    # Squared lower bound for the positive witness's normal coordinate.
    C = (4 * m - m * m - S) / (4 - S)
    # Upper bound used at the least admissible negative deficit H_0.
    W = (n + m) / 2 - n / 4 - (n - m) ** 2 / (4 * n) - H * H / (4 * (4 - n))
    need(0 < H and 2 * m < n < S and 0 < C and 0 < W)
    need((S - 2 * m) ** 2 * W < H * H * C)
    print("nonedge with one common neighbor has squared chord > .88")
