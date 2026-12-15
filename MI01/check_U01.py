#!/usr/bin/env python3
"""Exact local identity checks for U01. Python 3, standard library only.
These check the Krylov endpoint and interpolation signs, not the theorem by sampling.
"""
from fractions import Fraction as F


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def mv(A, x):
    return [dot(row, x) for row in A]


def check_krylov(n):
    # Strictly diagonally dominant positive tridiagonal, w=e_1.
    Z = [[4+i if i == j else int(abs(i-j) == 1)
          for j in range(n+1)] for i in range(n+1)]
    w = Z[0][1:]
    D = [row[1:] for row in Z[1:]]
    u = [0]*(n-1)+[1]
    for q in (F(0), F(2, 7), F(3)):
        T = [[D[i][j]+q*w[i]*w[j] for j in range(n)] for i in range(n)]
        v, b = [0]+u, u
        for r in range(n+2):
            yv = [v[i+1]+q*w[i]*v[0] for i in range(n)]
            if r <= n:
                assert yv == b
                assert v[0] == int(r == n)
            else:
                # U2 need not extend past n: these examples genuinely stop.
                assert yv != b
            v, b = mv(Z, v), mv(T, b)
    print(f"Krylov n={n}: exact through r={n}; fails at r={n+1} as expected")


def dd(t, y):
    a = list(y)
    for k in range(1, len(t)):
        a = [(a[j+1]-a[j])/(t[j+k]-t[j]) for j in range(len(a)-1)]
    return a[0]


def product(xs):
    z = F(1)
    for x in xs:
        z *= x
    return z


def check_sign(n, a, b):
    # kappa=a/b. All data are exact: the abscissae are rational b-th powers.
    # Alternate support and interpolation nodes, starting with positive mass.
    t = [F(i)**b for i in range(1, 4*n+4)]
    f = {x: F(1, i**a) for i, x in enumerate(t, 1)}
    knots, support = t[1::2], t[::2]
    assert len(knots) == 2*n+1 and len(support) == 2*n+2
    e = F(3)**b
    assert knots[0] < e
    g = {x: (x-e)*f[x] if n >= 2 else f[x] for x in t}
    for j, x in enumerate(support):
        y = knots+[x]
        full = dd(y, [f[z] for z in y])
        tail = dd(y[1:], [f[z] for z in y[1:]])
        assert full < 0 < tail
        G = dd(y, [g[z] for z in y])
        if n >= 2:
            assert G == (knots[0]-e)*full + tail and G > 0
        else:
            assert G == full
        L = sum(g[z]*product((x-w)/(z-w) for w in knots if w != z)
                for z in knots)
        assert g[x]-L == G*product(x-z for z in knots)
        assert (g[x]-L)*(-1)**j*(1 if n == 1 else -1) > 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled (no -O)")
    for n in (1, 2, 3):
        check_krylov(n)
        for a, b in ((1, 1), (2, 1), (3, 1), (2, 3), (5, 2)):
            check_sign(n, a, b)
        print(f"Interpolation n={n}: 1, 2, 3, 2/3, 5/2 passed")
    print("PASS: local identities only; not Lean or a finite proof of the conjecture.")

