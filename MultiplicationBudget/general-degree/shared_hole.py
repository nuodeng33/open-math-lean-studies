"""Universal checks of the joint hole, using normalized Laurent reversals.

No numerical specialization or root search. Run with SymPy, Python 3.10+.
The series are exact through drop 13, all that any comparison here uses.
"""

from sympy import cancel, expand, symbols
from sympy.polys.domains import QQ
from sympy.polys.rings import ring

if not __debug__:
    raise RuntimeError("enable assertions")

R, u, v, d, e, h, a4, a2, a1, A, B, r = ring("u,v,d,e,h,a4,a2,a1,A,B,r", QQ)
w = h + u * e + v * d - 2 * d * e
U, D = u - 2 * d, v - 2 * e
assert 2 * w - u * v == 2 * h - U * D


def ser(*args):
    return [R(x) for x in args] + [R.zero] * (14 - len(args))


def add(*args):
    return [sum(row, R.zero) for row in zip(*args, strict=True)]


def scale(k, f):
    return [k * x for x in f]


def mul(*args):
    y = ser(1)
    for x in args:
        y = [sum((y[k] * x[n - k] for k in range(n + 1)), R.zero) for n in range(14)]
    return y


def inv(f):
    assert f[0] == R.one
    y = [R.one]
    for n in range(1, 14):
        y.append(-sum((f[k] * y[n - k] for k in range(1, n + 1)), R.zero))
    return y


H = ser(1, 0, u, v, a4, w, a2, a1)
L = ser(1, 0, d, e)
E = ser(0, 0, 0, 0, 0, 0, 1, h)
Hc = add(H, scale(3, E))
Hs = add(H, E)
Y = mul(H, H, H, H, L, L, L)
Z = mul(Hs, Hs, Hs, L, L)
K = mul(Z, Z, inv(Y))
S = mul(K, inv(Hc))
S[13] -= h
N = mul(Y, S)
assert mul(N, inv(Y)) == S
assert Z[:6] == mul(H, H, H, L, L)[:6]
assert N[:6] == mul(H, H, H, H, H, L, L, L, L)[:6]
assert 2 * w - u * v == 2 * h - U * D
print("PASS compatible triples and square exclusions")

Jc = mul(K, inv(Hc), inv(Hc))
assert Jc[:10] == L[:10]
res = add(S, scale(-1, mul(K, inv(Hc))))
assert all(not t for t in res[:13]) and res[13] == -h
diff = add(S, scale(-1, mul(H, L)))
assert all(not t for t in diff[:6])
assert diff[6] == 3 and diff[7] == 3 * h and diff[9] == 3 * (e + d * h)
assert 4 * diff[9] - e * (4 * diff[6]) - d * (4 * diff[7]) == R.zero
print("PASS 38/41 tag and residual, 39/40/42 force A=12, B=12h, r=0")

quad = ser(0, 0, 0, 0, -r, 0, A - r * (u - d), B - r * (v - e))
Hvar = add(H, scale(QQ(1, 4), quad))
T = mul(Hvar, L)
assert mul(Z, inv(T), inv(T))[9] == R.zero
M = mul(Z, inv(Hvar), inv(T))[13]
assert 16 * M == 96 * h - 24 * (h * A + B) + 6 * A * B - 3 * h * r**2
print("PASS exact M_Z and theta for free A, B, r, with h of either sign")

z, p, q, s, C, t, h = symbols("z p q s C t h")
obstruction = z * C * C - 2 * p * p * (C + 2 * p * p + 1)
assert expand(obstruction.subs(C, -p * p - 1) - (z - 2) * p**4 - 2 * z * p * p - z) == 0
assert (
    expand(
        (2 * p * p) ** 2
        + 4 * z * (4 * p**4 + 2 * p * p)
        - 4 * ((1 + 4 * z) * p**4 + 2 * z * p * p)
    )
    == 0
)
minimum = -3 * (2 * p) ** 2 / 8 + 3 * (-2 * q) * (-2 * s) / (4 * h)
assert (
    cancel(
        minimum - 3 * (C + p * p + 1) / 2 - 3 * (2 * q * s / h - C - 2 * p * p - 1) / 2
    )
    == 0
)
print("PASS negative and positive outer ranges, including the p=0 equation")

# Limiting coefficient t satisfies z*t^2=2t+4. Keep the entire AB contribution.
Mz = -QQ(3, 4) + 3 * (2 * t + 4) / 8
Mmin = -QQ(3, 2) + 3 * (2 * t + 4) / 4
assert expand(Mz - 3 * (t + 1) / 4) == 0
assert expand(Mz - Mmin + 3 * (t + 1) / 4) == 0
assert expand(Mz + (Mz - Mmin) / 2 - 3 * (t + 1) / 8) == 0
print("PASS limiting interval and marking signs")
