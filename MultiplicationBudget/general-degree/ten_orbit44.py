"""Symbolic coefficient check for TEN-ORBIT-44. The letter t denotes alpha."""

import sympy as sp

X, l, m, u, v, c, a, b, t, z, bb, p, d, e, j, r, x, y, k = sp.symbols(
    "X l m u v c a b t z w p d e j r x y k"
)


def trim(poly, low=0):
    return sp.Add(*[w * X**i for (i,), w in sp.Poly(poly, X).terms() if i >= low])


def cf(poly, i):
    return sp.expand(poly).coeff(X, i)


def div(num, den, low=0):
    num = sp.expand(num)
    den = sp.expand(den)
    deg = sp.degree(den, X)
    out = 0
    for i in range(sp.degree(num, X) - deg, low - 1, -1):
        w = cf(num, i + deg) / cf(den, deg)
        out += w * X**i
        num = sp.expand(num - w * den * X**i)
    return out


h = sp.symbols("h")
L = X**4 + l * X**2
H = sp.expand(L**2 + (u * X**2 + v * X) * L + h * X**3 + c * L + a * X**2 + b * X)
K = L + t * X**2 + z
T = H * L
A = -2 * t * T + 2 * bb * H
P = (
    2 * H * X**2
    + p * H
    + d * L * X**2
    + e * L
    + j * X * L
    + r * X**3
    + x * X**2
    + y * X
    + k
)
U = sp.expand(K * P + A)
res = cf(div(U, H, -1), -1)
assert sp.expand(res - r + d * v - j * t + j * u) == 0


def invprod(B, C, n):
    a = []
    for i in range(n):
        v = sp.expand((B[i] - sum(a[i - j] * C[j] for j in range(1, i + 1))) / C[0])
        a.append(v)
    return a


def tab(poly, deg, n=10):
    vv = sp.Poly(poly, X)
    return [vv.nth(deg - j) if deg >= j else 0 for j in range(n)]


def conv(v, w, n=10):
    return [sp.expand(sum(v[i - j] * w[j] for j in range(i + 1))) for i in range(n)]


U0 = tab(U, 14)
P0 = tab(P, 10)
K0 = tab(K, 4)
g0 = invprod(conv(U0, conv(P0, P0)), tab(2 * (U + K * P), 14), 10)
f0 = [sp.expand(i / 2 - j) for i, j in zip(conv(U0, P0), conv(K0, g0), strict=True)]
gs = [sp.expand(i - j) for i, j in zip(g0, tab(T * H, 20))]
fc = [sp.expand(i - j) for i, j in zip(f0, tab(T * T, 24))]
ff = [sp.expand(i - fc[4] * j) for i, j in zip(fc, [0] * 4 + tab(H * T, 20))]

args = {p: l + t / 2, j: 0}
assert sp.expand(ff[7].subs(args) - res.subs(args)) == 0
assert ff[6].diff(e) == ff[9].diff(y) == 1
assert not ff[6].has(y)
args.update({h: t * v, r: d * v})
for i, h0 in [(6, e), (9, y)]:
    args[h0] = sp.factor(sp.solve(ff[i].subs(args), h0)[0])


def sb(term):
    return sp.factor(term.subs(args))


assert not sb(ff[7])
Nv = sb(gs[4])
cx = sb(gs[6] - Nv * (4 * l + 2 * u))
cy = sb(gs[7] - Nv * (2 * v))
B = sb(gs[9] - Nv * (cf(H * H, 11)) - cx * v - cy * (3 * l + u))
C = (-8 * d * t - 4 * l * l * t + t**3 - 16 * bb) / 16
assert not sp.expand(sb(fc[4]) - (d + l**2 / 4 - l * t / 2 + 7 * t**2 / 16 + z))
assert not sp.expand(cx - C) and not cy and not sp.expand(B - v * C)
print("High division, residue redundancy and three G cross coordinates verified")


def reduce(term):
    out = sb(term)
    slots = {}
    for p0, b0 in [
        (14, T * X**2),
        (13, T * X),
        (12, T),
        (11, H * X**3),
        (10, H * X**2),
        (9, H * X),
        (8, H),
        (6, L * X**2),
        (5, L * X),
        (4, L),
        (3, X**3),
    ]:
        slots[p0] = sp.factor(cf(out, p0))
        out = sp.expand(out - slots[p0] * b0.subs(h, t * v))
    return slots


M = reduce(-U)
N = reduce(P)
assert M[14] == -2 and not M[13] and not M[11]
assert not sp.expand(M[10] + d - l * t + t * t / 2 + 2 * z)
assert not M[9] and not M[5] and M[3].expand() == d * b - d * v * z
assert N[10] == 2 and not N[9] and N[6] == d and not N[5] and N[3] == d * v
print("Leading low square coordinates verified")


def check_scaled():
    F = X**24 - 2 * X**14 + 2 * X**4
    G = X**20 + 2 * X**10 + 2
    assert sp.expand(F * G - X**44 - 4 * X**4) == 0
    for exponent, desired in [
        (12, [sp.Rational(1, 8), 0]),
        (8, [0, sp.Rational(1, 8)]),
    ]:
        rem = sp.rem(-(X**exponent) * sp.invert(G, F, X), F, X)
        assert [cf(rem, i) for i in [22, 18]] == desired
    v1 = sp.rem(4 * sp.invert(F, G, X), G, X)
    u1 = sp.div(4 - F * v1, G, X)[0]
    v2 = sp.rem(-u1 * v1 * sp.invert(F, G, X), G, X)
    assert not sp.expand(u1 - X**20 / 2 + 3 * X**10 / 2 - 2)
    assert not sp.expand(v1 + X**16 / 2 + X**6 / 2)
    assert not sp.expand(v2 - 3 * X**12 / 8 - 5 * X**2 / 16)
    print("Two scale pivots and the divergent constant obstruction verified")


def check_low_motion():
    # For finite positions write x' and y' for the low input difference.
    # Eliminate y' by multiplying (x' y') r'^2=(r'x')(r'y').
    sD, vD, theta, p0, w0, y0, Y0, J0, b0, theta0 = sp.symbols(
        "D v theta p0 w0 y0 Y0 J0 b0 theta0"
    )
    sigma = theta0 - 4 * w0 / (theta * vD)
    LHS = sD * (Y0 * (y0 + vD * sigma) - 2 * (J0 + w0 + b0 * sigma))
    RHS = (p0 + 4 * sigma) * (y0 + vD * sigma)
    assert not sp.cancel(sp.expand(RHS - LHS).coeff(w0, 2) - 64 / (theta**2 * vD))
    print("Quadratic coefficient of the finite-position test verified")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check_scaled()
    check_low_motion()
