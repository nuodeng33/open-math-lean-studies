"""Symbolically verify the cancellation and signs in SHARED-ESCAPE.
Use normalized reversals through drop 13 with independent indeterminates.
"""

from sympy.polys.domains import QQ
from sympy.polys.rings import ring

if not __debug__:
    raise RuntimeError("enable assertions")

(
    R,
    u,
    v,
    d,
    e,
    w,
    h4,
    h2,
    h1,
    p,
    q,
    s,
    t0,
    u0,
    ell,
    a,
    b,
    c,
    A,
    B,
    C,
    E4,
    E6,
    E7,
    E8,
    E9,
    E10,
    E11,
    E12,
    E13,
    lam,
    mu,
    x,
    y,
    r,
) = ring(
    "u,v,d,e,w,h4,h2,h1,p,q,s,t0,u0,ell,a,b,c,A,B,C,E4,E6,E7,E8,E9,E10,E11,E12,E13,lam,mu,x,y,r",
    QQ,
)


def rev(**kw):
    f = [R.zero] * 14
    for i, t in kw.items():
        f[int(i[1:])] = R(t)
    return f


def add(*terms):
    return [sum(row, R.zero) for row in zip(*terms, strict=True)]


def scale(c, f):
    return [i * c for i in f]


def shift(k, f):
    return [R.zero] * k + f[: 14 - k]


def mul(*terms):
    a = rev(i0=1)
    for b in terms:
        a = [sum((a[j] * b[k - j] for j in range(k + 1)), R.zero) for k in range(14)]
    return a


def inv(f):
    assert f[0] == R.one
    g = [R.one]
    for n in range(1, 14):
        g.append(-sum((f[k] * g[n - k] for k in range(1, n + 1)), R.zero))
    return g


def minus(a, b):
    return add(a, scale(-1, b))


def tag(f):
    return (f[6], f[7], f[9] + (u - d) * f[7] + (v - e) * f[6])


H = rev(i0=1, i2=u, i3=v, i4=h4, i5=w, i6=h2, i7=h1)
L = rev(i0=1, i2=d, i3=e)
psi = rev(i0=1, i2=u - d, i3=v - e)
h = w - u * e - v * d + 2 * d * e
P = add(scale(p, psi), rev(i2=q, i3=s))
# Arbitrary independent constants in D1,D2.
D1 = add(H, shift(4, P), rev(i8=a))
D2 = add(H, shift(4, scale(2, P)), rev(i8=b))
J = add(L, rev(i4=c, i6=A, i7=B, i8=E8, i9=C, i10=E10, i11=E11, i12=E12, i13=E13))
# K corresponds to a true lower mark up to a centered remainder at drop 12.
K = add(
    mul(D1, D1, add(J, rev(i4=2 * ell), shift(8, scale(ell**2, inv(J))))), rev(i12=E4)
)
# S is the exact 38/41 test at the displayed drops.
S = add(
    mul(D2, add(J, rev(i4=t0 + 2 * ell), shift(8, scale(u0 + ell**2, inv(J))))),
    shift(8, scale(lam, L)),
    rev(i12=mu),
)
T = tag(mul(K, inv(H), inv(H)))
assert T[0] - 2 * q == A and T[1] - 2 * s == B and T[2] + 2 * p * h == tag(J)[2]
res = minus(minus(S, mul(K, inv(H))), shift(4, scale(t0, H)))
assert all(not res[k] for k in (*range(8), 9))
cc = u0 + 2 * p * t0 - p**2
assert res[10] - d * res[8] == (u - 2 * d) * cc + 2 * (t0 - p) * q
assert res[11] - e * res[8] == (v - 2 * e) * cc + 2 * (t0 - p) * s
assert res[13] == h * (u0 + p**2) - 2 * q * s
assert (t0 + 2 * ell) ** 2 - 4 * (u0 + ell**2) == t0**2 + 4 * ell * t0 - 4 * u0
print("PASS octics with free constants, three tag changes and three upper equations")
# Normalize H+E0 using x=A/4, y=B/4, r=parameter r/4.
E0 = add(scale(-r, psi), rev(i2=x, i3=y))
HH = add(H, shift(4, E0))
Z = mul(
    H,
    H,
    H,
    L,
    L,
    rev(i0=1, i4=E4, i6=E6, i7=E7, i8=E8, i9=E9, i10=E10, i11=E11, i12=E12, i13=E13),
)
dz = minus(mul(Z, inv(HH), inv(HH), inv(L)), mul(Z, inv(H), inv(H), inv(L)))
lin = mul(Z, E0, inv(H), inv(H), inv(H), inv(L))
assert dz[13] == -2 * lin[9] - 3 * h * r**2 + 6 * x * y
assert mul(dz, inv(L))[9] == R.zero
print("PASS varying A,B,r jointly in M_Z and theta")
