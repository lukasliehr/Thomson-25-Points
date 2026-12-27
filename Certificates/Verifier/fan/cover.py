"""Exact covering bound for the N=25 Thomson sublevel. Python 3 standard library."""
from fractions import Fraction as Q
from math import comb

N, U, C = 25, Q("243.8127603"), Q("0.795")
S = 10**12
h = [Q(x, S) for x in [
    890853764333, 680349477142, 489804164429, 329918010230,
    203093549915, 112259793211, 51461980910, 18442258125,
    2864696307, 0, 0, 1749061525, 1278312217, 1019636112,
]]
e = [Q(x, S) for x in [
    0, -53128502933, -90078913825, -117314400693, -123374052174,
    -105121126062, -70315735822, -33835262820, -9160491701,
    0, 0, -1184499293, -863419480, -196106883,
]]
b = Q(16987185683, S)


def require(ok):
    if not ok:
        raise ArithmeticError("certificate check failed")


def add(p, q):
    out = [Q(0)] * max(len(p), len(q))
    for poly in p, q:
        for i, x in enumerate(poly):
            out[i] += x
    return out


def mul(p, q):
    out = [Q(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i + j] += x * y
    return out


def legendre(coeffs, arg):
    """Power coefficients of sum_l coeffs[l] P_l(arg(x))."""
    prev, curr, val = [Q(0)], [Q(1)], [Q(0)]
    for k, weight in enumerate(coeffs):
        val = add(val, mul([weight], curr))
        prev, curr = curr, add(
            mul([Q(2 * k + 1, k + 1)], mul(arg, curr)),
            mul([Q(-k, k + 1)], prev),
        )
    return val


def certify(p):
    """Prove p >= 0 on [0,1] by exact Bernstein subdivision."""
    def check(row, depth):
        if min(row) >= 0:
            return 1
        require(depth < 40)
        left, right = [row[0]], [row[-1]]
        while len(row) > 1:
            row = [(x + y) / 2 for x, y in zip(row, row[1:])]
            left.append(row[0])
            right.append(row[-1])
        return check(left, depth + 1) + check(right[::-1], depth + 1)

    n = len(p) - 1
    return check([sum(p[j] * Q(comb(i, j), comb(n, j)) for j in range(i + 1))
                  for i in range(n + 1)], 0)


def verify():
    require(len(h) == len(e) and e[0] == 0)
    require(all(a > 0 or a == u == 0 for a, u in zip(h[1:], e[1:])))
    # On [0,1], substitute chord r = 2x and polar product u = -1+(1+C)x.
    pair = certify(add([1], mul([0, -2], legendre(h, [1, 0, -2]))))
    polar = certify(add([-b], legendre(e, [-1, 1 + C])))
    loss = sum(u * u / (2 * a) for a, u in zip(h[1:], e[1:]) if a)
    bound = comb(N, 2) * h[0] - Q(N, 2) * sum(h[1:]) + N * b - loss
    require(bound > Q("243.81545") > U)
    print(f"cover  E > 243.81545 if max_i u.x_i <= {C} for a unit u")
    print(f"Bernstein intervals  pair {pair}, polar {polar}")


if __name__ == "__main__":
    verify()
