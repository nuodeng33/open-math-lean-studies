"""Laurent coefficient identities at finite quartics, using exact polynomials."""

import sympy as s

if not __debug__:
    raise RuntimeError("enable assertions")
r, d, e, U, D, h, Z4, Z2, Z1 = s.symbols("r d e U D h Z4 Z2 Z1")
u = U + 2 * d
v = D + 2 * e
w = h + u * e + v * d - 2 * d * e
z = [1, 0, u, v, Z4, w, Z2, Z1]
psi = [1, 0, U + d, D + e, 0, 0, 0, 0]
L = [1, 0, d, e, 0, 0, 0, 0]
N = 2 * r - s.Rational(1, 2)


def con(a, b):
    return list(
        map(s.expand, [sum(a[i] * b[k - i] for i in range(k + 1)) for k in range(8)])
    )


def add(*p):
    return list(map(s.expand, [sum(h) for h in zip(*p)]))


def sc(c, p):
    return [c * v for v in p]


def powl(k):
    out = [1]
    for i in range(1, 8):
        out.append(
            s.expand(
                sum(((1 + k) * j - i) * L[j] * out[i - j] for j in range(1, i + 1)) / i
            )
        )
    return out


def S(i):
    return sc(s.binomial(-s.Rational(1, 2), i), con(con(z, z), powl(1 - i)))


Z6 = [0] * 8
# power k in c retains coefficients at row 20−4k through 13−4k
H0 = z
H1 = sc(-r, psi)


def P(i):
    return add(
        S(i), sc(-1, con([1, 0, d, e, 0, 0, 0, 0], sumform(i))), sc(-N, sumform(i - 1))
    )


def sumform(i):
    if i == 0:
        return con(H0, H0)
    if i == 1:
        return sc(2, con(H0, H1))
    if i == 2:
        return con(H1, H1)
    return Z6


C = s.symbols("C")


def align(p, drop=0):
    return [0] * drop + p + [0] * (24 - drop - len(p))


def sladd(*p):
    return [s.expand(sum(u)) for u in zip(*p)]


def mult(a, b):
    return [s.expand(sum(a[i] * b[k - i] for i in range(k + 1))) for k in range(24)]


raw = sladd(*[sc(C**i, align(P(i), 4 * i)) for i in range(5)])
H = sladd(align(H0), sc(C, align(H1, 4)))
t = raw[8]
raw = sladd(raw, sc(-raw[8], align(mult(H, align(L))[:16], 8)))
x, y = raw[10:12]
raw = sladd(raw, sc(-x, align(H[:14], 10)), sc(-y, align(H[:13], 11)))
raw = sladd(raw, sc(-raw[12], align(H[:12], 12)))
u1, v1 = raw[14:16]
# C1 and C2 via B only <=6. indexing from 24 now.

raw[:14] = [0] * 14
# Discard negative slots before multiplying B by L. The old correction
# adds exactly one copy of S_-1 to the cubic coefficient below.
raw[21:] = [0] * 3
Y = sladd(
    mult(raw, align(L)),
    sc(N * C, align(raw[:20], 4)),
    sc(-t * t / 4, align(con(L, L), 16)),
    sc(-t * x / 2, align(L[:6], 18)),
    sc(-t * y / 2, align(L[:5], 19)),
)
Y = sladd(Y, sc(-u1, align(H[:10], 14)), sc(-v1, align(H[:9], 15)))
Y = sladd(Y, sc(-Y[16], align(H[:8], 16)))
C1, C2 = Y[18:20]
C3 = s.expand(Y[21] - e * C1 - d * C2 + C**4 * S(4)[5])


def highest(f, degree, wanted):
    assert s.degree(f, C) <= degree
    assert s.expand((f.coeff(C, degree) - wanted).subs(h, 0)) == 0


T = (24 * r**2 - 8 * r + 3) / 8
V = (16 * r**3 - 8 * r**2 + 6 * r - 5) / 16
B = (192 * r**4 - 128 * r**3 + 144 * r**2 - 240 * r + 101) / 256
F = (1536 * r**4 - 1024 * r**3 + 704 * r**2 - 576 * r + 220) / 256
t1 = -2 * r
v1c = (3 - 8 * r**2) / 8
b1 = (-8 * r**3 + 9 * r - 4) / 8
highest(t, 2, T)
highest(C3, 4, F * U * D)
d1 = s.expand(D * x - U * y)
delta = s.cancel(d1.coeff(C, 1).subs(h, 0) / t1)
assert delta.diff(r) == 0 and delta.diff(Z2) == D
for (p, q), f, g, j in zip(
    ((x, y), (u1, v1), (C1, C2)), (T, V, B), (t1, v1c, b1), (2, 3, 4), strict=True
):
    highest(p, j, f * U)
    highest(q, j, f * D)
    highest(s.expand(D * p - U * q), j - 1, g * delta)
ratio = con(z, powl(-1))
assert s.expand((D * ratio[6] - U * ratio[7]).subs(h, 0) - delta) == 0
print("transverse coefficient", delta)
print("all Laurent identities PASS")
