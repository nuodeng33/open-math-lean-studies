"""Exact spot checks of the classical reconstruction in GENERAL.md.

Uses the Python standard library. Coefficients are in ascending order.
The dimension and connectedness arguments do not follow from sampling.
"""
from fractions import Fraction as Q
from itertools import combinations
from random import Random


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def trim(p):
    while len(p) > 1 and not p[-1]:
        p.pop()
    return p


def coeff(p, i):
    return p[i] if i < len(p) else 0


def add(*ps):
    return trim([sum(coeff(p, i) for p in ps) for i in range(max(map(len, ps)))])


def scale(a, p):
    return trim([a * b for b in p])


def mul(u, v):
    p = [0] * (len(u) + len(v) - 1)
    for i, a in enumerate(u):
        for j, b in enumerate(v):
            p[i + j] += a * b
    return trim(p)


def move(p, t):
    out = [0]
    for a in reversed(p):
        out = mul(out, [t, 1])
        out[0] += a
    return trim(out)


def reduce_by(p, basis):
    rest = p[:]
    for b in reversed(basis):
        rest = add(rest, scale(-coeff(rest, len(b) - 1), b))
    return rest


def divide_monic(p, b):
    check(b[-1] == 1 and len(b) > 1, "divisor")
    rest = p[:]
    out = [0] * max(1, len(p) - len(b) + 1)
    while len(rest) >= len(b):
        j = len(rest) - len(b)
        out[j] = rest[-1]
        rest = add(rest, scale(-rest[-1], [0] * j + b))
    return trim(out)


def split(p):
    """Successively match the top coefficients of the monic square."""
    d = (len(p) - 1) // 2
    check(len(p) == 2*d + 1 and p[-1] == 1, "monic split")
    f = [0] * d + [1]
    for j in reversed(range(d)):
        known = sum(f[k] * f[d+j-k] for k in range(j+1, d))
        f[j] = (p[d+j] - known) * Q(1, 2)
    r = add(p, scale(-1, mul(f, f)))
    check(len(r) <= d, "square remainder")
    return f, r


def raw(m, rng):
    """Use independent dense integer rows with nonzero final pivots."""
    pool = [[1], [0, 1]]

    def row():
        cs = [rng.randrange(-3, 4) for _ in pool[:-1]] + [rng.choice([-1, 1])]
        return add(*(scale(c, p) for c, p in zip(cs, pool)))

    operands = {}
    for i in range(1, m+1):
        a, b = row(), row()
        pool.append(mul(a, b))
        operands[i] = (scale(a[-1], a), scale(b[-1], b))
    p = row()
    offset = Q(p[-2], p[-1] * (2**m))
    centered = move(scale(p[-1], p), -offset)
    differences = {}
    for i in range(3, m+1):
        a, b = operands[i]
        d = scale(Q(1, 2), move(add(a, scale(-1, b)), -offset))
        d[0] = 0
        differences[i] = trim(d)
    return centered, differences


def check_program(m, rng, stats):
    p, diff = raw(m, rng)
    check(len(p) == 2**m + 1 and p[-2] == 0, "center")
    f, r = {m: p}, {}
    for j in range(m, 2, -1):
        f[j-1], r[j] = split(f[j])

    basis = [[1], [0, 1], [0, 0, 1], [0, 0, 0, 0, 1]]
    check(reduce_by(f[2], basis) == [0], "quartic")
    for j in range(3, m+1):
        d = diff[j]
        check(reduce_by(d, basis[:-1]) == [0], "old half difference")
        check(reduce_by(add(r[j], mul(d, d)), basis) == [0], "residual in span")
        new = reduce_by(f[j], basis)
        check(new == reduce_by(add(mul(f[j-1], f[j-1]), scale(-1, mul(d, d))), basis),
              "reproduce next pivot")
        basis.append(new)

    if m >= 3:
        a, b = f[3][6], f[3][5]
        alpha = f[3][3] - Q(1, 2)*a*b
        check(alpha == -2 * coeff(diff[3], 2) * coeff(diff[3], 1), "product")
    if m >= 4:
        e = coeff(diff[4], 4)
        u = coeff(diff[4], 2) - Q(1, 2)*e*a
        v = coeff(diff[4], 1) - Q(1, 2)*e*b
        w, x = coeff(r[4], 6), coeff(r[4], 5)
        z = coeff(r[4], 3) - Q(1, 2)*(a*x + b*w)
        check((w, x, z) == (-2*e*u, -2*e*v, alpha*e**2-2*u*v), "fourth gate")
        check(z*z + 2*alpha*w*x == (alpha*e**2 + 2*u*v)**2, "discriminant")
        stats["four"] += 1

    for i in range(5, m+1):
        d = 2**(i-3)
        y = f[i-2]
        e = coeff(diff[i], 2*d)
        k = add(diff[i], scale(-e, y))
        k[0] = 0
        t = divide_monic(scale(-Q(1, 2), r[i]), y)
        t[0] = 0
        check(trim(t) == scale(e, k), "upper quotient")
        left = add(r[i], scale(2, mul(y, t)))
        check(reduce_by(add(left, scale(-e**2, r[i-1]), mul(k, k)), basis[:i]) == [0],
              "upper congruence")
        stats["upper"] += 1

        def project(poly):
            reduced = reduce_by(poly, basis[:i])
            return [coeff(reduced, j) for j in (d+2, d+1, 3)]

        a, b, c = project(r[i-1]), project(mul(t, t)), project(left)
        for j, k in combinations(range(3), 2):
            minor = a[j]*b[k] - a[k]*b[j]
            if minor:
                check(c[j]*b[k] - c[k]*b[j] == minor * e**2, "recover square")
                recovered = add(scale(e, y), scale(Q(1)/e, t))
                recovered[0] = 0
                check(trim(recovered) == diff[i], "recover half difference")
                stats["independent"] += 1
                break
        else:
            stats["dependent"] += 1


if __name__ == "__main__":
    rng = Random(672)
    counts = dict(four=0, upper=0, independent=0, dependent=0)
    samples = 0
    for budget in range(2, 9):
        for _ in range(8):
            check_program(budget, rng, counts)
            samples += 1
    check(counts["independent"] and counts["dependent"], "need both rank cases")
    print("PASS", samples, "raw circuits from 2 to 8 products", counts)
