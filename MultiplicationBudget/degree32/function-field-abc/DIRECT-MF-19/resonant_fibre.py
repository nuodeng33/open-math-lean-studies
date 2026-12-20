"""Singular finite flag at 2T=p beta for the 26-label A projection.
Run with assertions, python-flint 0.9.0 and the adjacent division files.
"""

from constant_fibre import H4, A, D, G, J, Lam, P, T, Z, beta, chart, p, s3
from division import (
    K,
    L,
    S,
    a,
    b,
    g,
    half,
    k,
    names,
    one,
    ring,
    substitute,
    u,
    w,
    x,
    y,
    z,
)
from flint import fmpq


def initial(poly, order):
    # chart() uses a,b for the original S14,S13 and x,y for p,beta.
    # z stands for r. K becomes K/L^2.  The four low B's stand for B_i/L^2.
    out = [{} for _ in range(3)]
    low = [names.index("B" + str(i)) for i in (8, 6, 5, 3)]
    for m, c0 in poly.to_dict().items():
        r = order - sum(m[2:5]) - 2 * (m[5] + m[10] + sum(m[i] for i in low))
        assert r >= 0
        if r <= 2:
            out[r][m] = c0
    return [
        substitute(chart(ring.from_dict(d), z), L=one, u=x * u, w=y * w) for d in out
    ]


def center(f):
    return f.subs({"u": fmpq(-1, 2), "w": fmpq(-1, 2), "g": 1, "z": fmpq(1, 2), "K": 0})


# Derivative at fixed p, beta along (U,V,gamma,r,kappa).
ids = (3, 4, 5, 11, 10)


def deriv(f, vec):
    return sum(c * f.derivative(i) for i, c in zip(ids, vec) if c)


def d1(f):
    return deriv(f, (1, 1, 2, -2, 0))


def grad(f):
    return [center(f.derivative(i)) for i in ids]


def laurent(f):
    # beta=m/p. Use z for m in coefficients.
    coeff = {}
    for ex, v in f.to_dict().items():
        assert not any(ex[2:12])
        t = list(ex)
        power = t[13] - t[12]
        t[11] = t[12]
        t[12] = t[13] = 0
        dest = coeff.setdefault(power, {})
        dest[tuple(t)] = dest.get(tuple(t), 0) + v
    return {i: ring.from_dict(row) for i, row in coeff.items() if ring.from_dict(row)}


M = x * y
s, A2, D1, P7, GG, JJ, Y0 = [
    initial(poly, n)
    for poly, n in (
        (s3, 2),
        (A, 3),
        (D, 3),
        (P, 3),
        (2 * (g + K * H4) * G - g * (g - 3 * L**2 - K * H4) * (beta * A - p * D), 7),
        (J, 5),
        (Z, 5),
    )
]
assert not GG[0]
for f in (s, A2, D1, P7, JJ, Y0):
    assert not center(f[0])
assert grad(s[0]) == [-M, -M, 0 * one, -M, -M * fmpq(1, 8)]
assert grad(A2[0]) == [2 * x, 0 * one, -x, 0 * one, half(x)]
assert grad(D1[0]) == [0 * one, 2 * y, -y, 0 * one, half(y)]
assert [center(d1(d1(f[0]))) for f in (s, A2, D1)] == [4 * M, 8 * x, 8 * y]
S1, C2, C1 = map(center, (s[1], A2[1], D1[1]))
F = [P7[i] - 2 * s[i] + half(y * A2[i] + x * D1[i]) for i in range(3)]
H = [JJ[i] - half(x * s[i]) + (a + x) * (x * D1[i] - y * A2[i]) * H4 for i in range(3)]
assert grad(F[0]) == [0 * one] * 4 + [half(M)]
assert center(d1(d1(F[0]))) == 16 * M
assert not center(GG[1])
B1 = center(d1(GG[1]))
A9 = center(F[1])
# Coefficient -2[X^-9] sqrt(S/X^16) under m=3H.
R9 = (
    5 * a**3 * b
    - 6 * a**2 * (3 * a * b - z) * H4
    - 12 * a * b * S[12]
    + 8 * a * S[9]
    - 2 * b**3
    + 8 * b * S[10]
    + 8 * (3 * a * b - z) * H4 * S[12]
    - 16 * S[7]
) * fmpq(1, 16)
assert laurent(A9) == {0: R9}
assert not any(grad(H[0])) and not center(d1(d1(H[0]))) and not center(H[1])
# Set U+1/2=xi. Corrections for (V-U,gamma-1-2xi,r-1/2+2xi,kappa)
# at weights xi^2, kappa and 1/L (the last multiplied by m).
W = half(y * C2 - x * C1)
dx2 = (0, 0, 4, 2, 0)
dk = (0, 0, fmpq(1, 2), fmpq(-1, 8), 1)
dt = (0, W, y * C2, S1 - W, 0)
assert (
    center(d1(d1(d1(H[0])))) * fmpq(1, 6) + center(deriv(d1(H[0]), dx2)) == -4 * x * M
)
assert center(deriv(d1(H[0]), dk)) == x * M
assert M * center(d1(H[1])) + center(deriv(d1(H[0]), dt)) == M * (
    -2 * x * A9 - (a + x) * B1 * fmpq(1, 8)
)
print("weighted Taylor equations at r=1/2 OK")

V0 = [l - 2 * A9 * r for l, r in zip(dt, dk)]


def linear(row):
    return center(deriv(row[0], V0)) + M * center(row[1])


def second(row):
    return (
        half(center(deriv(deriv(row[0], V0), V0)))
        + M * center(deriv(row[1], V0))
        + M**2 * center(row[2])
    )


G2 = second(GG) // M
assert G2 * M == second(GG)
T2 = second(H) + (a + x) * M * G2 * fmpq(1, 8)
J2 = T2 // M
assert T2 == J2 * M
N = 4 * x * A9 * G2 + J2 * B1
m = laurent(N)
assert min(m) == -5 and max(m) == 7
assert m[-5] == -R9 * z**6 * fmpq(1, 128)
assert m[7] == R9 * b**2 * fmpq(1, 2048)
m0 = laurent(N.subs({"b": 0}))
assert min(m0) == -5 and max(m0) == 4
assert m0[4] == R9.subs({"b": 0}) * z * (5 * a * z + 32 * S[9]) * fmpq(1, 1024)


def reduced(po):
    return substitute(po, b=0 * one, s9=-5 * a * z * fmpq(1, 32))


assert not reduced(m0[4])
assert reduced(m0[3]) == -z * reduced(R9) ** 2


def dif(f, key):
    return f.derivative(names.index(key))


assert dif(N, "s3") == half(x * M * B1)
assert dif(G2, "s6") == x * y**2
assert dif(G2, "s5") == -(x**2) * y
assert not dif(G2, "s3") and not dif(A9, "s3")
assert all(not dif(B1, n) and not dif(A9, n) for n in ("s3", "s6"))
assert min(laurent(B1)) == -3 and max(laurent(B1)) == 3
assert laurent(B1)[3] == b * fmpq(1, 16)
assert laurent(B1)[-3] == z**3 * fmpq(1, 4)
print("degree 12, opposite end signs, separation and simplicity OK")
HL = initial(4 * T * u * w + 2 * Lam * k, 2)
HP = initial(4 * T * u * w + 2 * k * (k + 2 * Lam), 2)
assert not center(HL[0]) and not center(HP[0])
assert center(d1(HL[0])) == -2 * M**2 and not center(d1(HP[0]))
assert linear(HP) == -(M**2) * A9 * H4
assert not dif(linear(HL), "s6") and not dif(linear(HL), "s3")
assert center(initial(k, 1)[0]) == half(M)
assert not center(d1(Y0[0]))
assert linear(Y0) == 3 * half(M * A9)
print("both original guards and coefficient of S0/K^3 OK")
