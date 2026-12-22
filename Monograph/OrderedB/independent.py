"""Independent coefficient and Jacobian checks for the two omitted ordered B parameters.

Use Python 3.10+ with standard library only.  The list of inputs and the
ordered multiplication formulas are read from the manuscript, not imported.
The fixed samples have leading coefficient 1 and vanishing degree 31.
"""
from __future__ import annotations

from fractions import Fraction as Q

START = [0, 2, -1, -2, -2, 1, 0, 0, 1, -2, 0, 0, 0, -1, 2, -2,
         -1, 0, -1, -1, 1, -2, -2, -1, -1, -2, 1, 2, 2, 2, 2, -2, 1]


def require(test, what):
    if not test:
        raise ValueError(what)


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def plus(*args):
    a = [0] * max(map(len, args))
    for u in args:
        for j, v in enumerate(u):
            a[j] += v
    return trim(a)


def times(a, b):
    c = [0] * (len(a) + len(b))
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            c[i+j] += u * v
    return trim(c)


def mix(weights, values):
    return plus(*([u * v for u in a] for v, a in zip(weights, values, strict=True)))


def monic_division(a, b):
    require(b[-1] == 1, "nonmonic")
    r = a[:]
    q = [0] * max(0, len(a)+1-len(b))
    for k in reversed(range(len(q))):
        t = r[k+len(b)-1]
        q[k] = t
        for j, u in enumerate(b):
            r[k+j] -= t * u
    r = trim(r)
    require(len(r) < len(b) and plus(times(q, b), r) == a, "division")
    return q, r


def value(p, x):
    a = 0
    for c in reversed(p):
        a = a*x + c
    return a


def gates(t):
    x, sq = [0, 1], [0, 0, 1]
    u = [0, 0, 0, t[0], 1]
    v = times(plus(u, [0, t[2], t[1]+1]), plus(u, [0, t[3], t[1]]))
    s = [x, sq, u]
    w = times(plus(v, mix(t[4:7], s)), plus(u, [0, t[7], t[8]]))
    j = plus(v, mix(t[13:16], s))
    r = times(plus(w, mix(t[9:13], s+[v])), j)
    h = plus(w, mix(t[21:25], s+[v]))
    z = times(plus(r, mix(t[16:21], s+[v, w])), h)
    y = mix(t[25:33], [[1]] + s + [v, w, r, z])
    return y, plus(h, [t[31]]), j


def actual(t):
    require(t[0] == 0 and t[32] == 1, "normalization")
    y, d, j = gates(t)
    q, r = monic_division(y, d)
    v, p = monic_division(q, d)
    w, l = monic_division(d, v)
    require(len(v) == len(j) == 9 and v[7:] == j[7:] == [0, 1], "octic")
    require(len(l) <= 7 and len(r) <= 9, "low reads")
    l, p = l+[0]*7, p+[0]*12
    a, b, k, m = v[6], v[5], w[2], w[1]
    h = v[3]-a*m-b*k+2*k*m
    alpha = t[12]-t[24]
    require(p[11] == alpha*h, "eleventh coefficient")
    e = (p[10]+alpha*l[6], p[9]-alpha*(a*h-l[5]))
    predicted = alpha*(v[4]*h-l[3]-(a-k)*l[5]-(b-m)*l[6]) + b*e[0]+a*e[1]
    require(p[7] == predicted, "seventh coefficient")
    return e, h, alpha


def section(t):
    u = t[:]
    e, _, _ = actual(t)
    u[10] -= e[0]
    u[9] -= e[1]
    require(actual(u)[0] == (0, 0), "old equations")
    return u


def determinant(a):
    n = len(a)
    require(all(len(r) == n for r in a), "not square")
    a = [list(r) for r in a]
    previous, sign = 1, 1
    for i in range(n-1):
        k = next((k for k in range(i, n) if a[k][i]), None)
        if k is None:
            return 0
        if i != k:
            a[i], a[k] = a[k], a[i]
            sign = -sign
        pivot = a[i][i]
        for j in range(i+1, n):
            for q in range(i+1, n):
                num = a[j][q]*pivot-a[i][q]*a[j][i]
                a[j][q], r = divmod(num, previous)
                require(r == 0, "inexact elimination")
        previous = pivot
    return sign*a[-1][-1]


def derivative(t, j):
    # Per-variable gate degrees through the products are bounded by
    # 1 (quartic), 2 (octic), 3 (twelfth), 5 (twentieth), 8 (output).
    # The centered formula is exact through degree eight.
    c = []
    for k, b in enumerate((0, 672, -168, 32, -3)):
        if not k:
            continue
        u = t[:]
        u[j] += k
        v = t[:]
        v[j] -= k
        c = plus(c, mix([b, -b], [gates(u)[0], gates(v)[0]]))
    require(all(x % 840 == 0 for x in c), "derivative")
    return [v//840 for v in c] + [0] * (33-len(c))


def jacobian(t):
    return list(zip(*(derivative(t, j) for j in range(33)), strict=True))


def main():
    for t in (START, section(START)):
        jac = jacobian(t)
        d = determinant(jac)
        d31 = determinant([r[1:32] for r in jac[:31]])
        require(d == -8*d31 and d % 101, "Jacobian regularity")
        print("columns 10,9", t[10], t[9], "errors, h, alpha", actual(t))
        print("full determinant", d, "mod 101", d % 101)
        print("centered determinant", d31, "mod 101", d31 % 101)
        y, fac, j = gates(t)
        print("J[7,8]", j[7:], "D[11,12]", fac[11:])
    require(determinant(jacobian(START)) % 101 == 99, "sample")


if __name__ == "__main__":
    main()
