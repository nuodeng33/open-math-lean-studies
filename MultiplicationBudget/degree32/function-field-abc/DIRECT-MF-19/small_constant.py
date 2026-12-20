"""Exact small-K A branches over all labels except the constant of S.
Inside the heads x,y are p,beta and a,b are the original S14,S13.
"""

import sympy as sp
from constant_fibre import (
    H4,
    A,
    D,
    G,
    J,
    K,
    L,
    Lam,
    P,
    S,
    T,
    Z,
    a,
    b,
    beta,
    chart,
    g,
    half,
    k,
    names,
    one,
    p,
    ring,
    s3,
    substitute,
    u,
    w,
    x,
    y,
    z,
)
from division import eta as h
from flint import fmpq as Q


def split(poly, degree):
    parts = [{} for _ in range(3)]
    for m, c in poly.to_dict().items():
        j = degree - sum(m[2:5]) - 2 * m[5] + m[10] - sum(m[26:])
        assert j >= 0
        if j <= 2:
            parts[j][m] = c
    ans = []
    # Here K stands for K L, B15/L=p beta h, B_i/B15 are data.
    args = {n: ring.gen(i) * h * x * y for i, n in enumerate(names) if i > 26}
    for row in parts:
        r = chart(ring.from_dict(row), z)
        ans.append(substitute(r, L=one, u=x * u, w=y * w, B15=h * x * y, **args))
    return ans


def star(f):
    return substitute(f, z=h + half(one)).subs({"u": Q(-1, 2), "w": Q(-1, 2), "g": 1})


M = x * y
mh = M * h
E, R, S1, F, Gf, H, Y0 = [
    split(f, i)
    for f, i in (
        (s3, 2),
        (A, 3),
        (D, 3),
        (P, 3),
        (2 * (g + K * H4) * G - g * (g - 3 * L**2 - K * H4) * (beta * A - p * D), 7),
        (J, 5),
        (Z, 5),
    )
]
H = [
    H[i] - half(x * E[i]) + (a + x) * (x * S1[i] - y * R[i]) * H4 - mh * R[i]
    for i in range(3)
]
assert not Gf[0] and not star(Gf[1]) and not star(H[1])
for f in (E, R, S1, F, H, Y0):
    assert not star(f[0])
assert E[0] == M * (2 * u * w + h - z)
assert R[0] == x * (2 * g * u + one)
assert S1[0] == y * (2 * g * w + one)
assert F[0] == M * ((3 - 2 * g) * (u + w) + 8 * u * w - 2 * g * z + g * h + h)
assert not any(star(H[0].derivative(i)) for i in (3, 4, 5, 11))
e, aa, bb, ff = [star(r[1]) for r in (E, R, S1, F)]
gam = half(y * aa + x * bb) + ff - 2 * e
uu = half(gam - h * y * aa)
vv = half(gam - h * x * bb)
dr = -uu - vv + h * e
v = {3: uu, 4: vv, 5: gam, 11: dr}


def diff(f):
    return sum(c * star(f.derivative(i)) for i, c in v.items())


def second(row):
    return (
        half(sum(c * diff(row[0].derivative(i)) for i, c in v.items()))
        + mh * diff(row[1])
        + mh**2 * star(row[2])
    )


for row in (E, R, S1, F):
    assert not (diff(row[0]) + mh * star(row[1]))
assert star(split(k, 1)[0]) == half(M * (1 - h))
assert star(split(4 * T * u * w + 2 * k * Lam, 2)[0]) == M**2 * h * (1 + half(h))
assert star(split(4 * T * u * w + 2 * k * (k + 2 * Lam), 2)[0]) == 3 * half(mh**2)
print("high centre, tangent, original guards OK")


# In the rest of the check z denotes the fixed m=3xy-4S11.
def rational_h(poly):
    # Replace h by (M-z)/(4M), and verify the apparent poles cancel.
    d = poly.degrees()[9]
    if d < 0:
        return 0 * one
    num = 0 * one
    for m, c in poly.to_dict().items():
        i = m[9]
        m0 = m[:9] + (0,) + m[10:]
        num += ring.from_dict({m0: c}) * ((M - z) * H4) ** i * M ** (d - i)
    quo, rem = divmod(num, M**d)
    assert not rem
    return quo


gg = rational_h(diff(Gf[1]) + mh * star(Gf[2]))
jrow = rational_h(second(H)) + (a + x) * (M - z) * gg * Q(1, 32)
jj, rem = divmod(jrow, M - z)
assert not rem


def coeff(f, i, j):
    return ring.from_dict(
        {
            m[:12] + (0, 0) + m[14:]: c
            for m, c in f.to_dict().items()
            if m[13] == i and m[12] == j
        }
    )


A9 = (
    a**3 * b
    + 3 * a**2 * z
    - 12 * a * b * S[12]
    + 16 * a * S[9]
    - 4 * b**3
    + 16 * b * S[10]
    - 4 * z * S[12]
    - 32 * S[7]
) * Q(1, 32)
alpha = A9 * Q(1, 16)
assert rational_h(diff(Y0[0]) + mh * star(Y0[1])) == -(M - z) * H4 * A9
c1 = coeff(gg, 2, 1)
c2 = coeff(gg, 1, 2)
c3 = 32 * coeff(jj, 2, 1)
ell = -3 * half(a**2 * b) - 5 * half(a * z) + 12 * b * S[12] - 16 * S[9]
nn = 7 * half(a**3) - 12 * a * S[12] - 6 * b**2 + 16 * S[10]
assert gg == alpha * (half(b * x**3) + 2 * y**3 + ell * x + nn * y) + (M - z) * (
    -alpha * x**2 + c1 * x + c2 * y
)
assert (
    32 * jj
    == (M - z)
    * (-alpha * (half(x**3) + 2 * y**2 + nn) + c1 * x**2 - 2 * c2 * M + z * c2 + c3 * x)
    - 1024 * alpha**2 * x
)
for i, c in enumerate((ell, nn, A9, c1, c2, c3)):
    assert not any(c.degrees()[26:])
    slots = [9, 10, 7, 5, 6, 3]
    assert (
        c.derivative(names.index("s" + str(slots[i])))
        == (-16, 16, -1, Q(-1, 4), Q(1, 4), 1)[i] * one
    )
    for j in slots[i + 1 :]:
        assert not c.degrees()[names.index("s" + str(j))]
print("two cubics, S0 coefficient, six independent parameters OK")


def test_resultants():
    p, b, d = sp.symbols("p b d")
    y, m, l, n, P, Q0, D0, A0 = -1, 3, 2, 4, 5, 7, 9, 11
    t = p * b - m
    f = (
        2 * b**3
        + sp.Rational(y, 2) * p**3
        + l * p
        + n * b
        + t * (-(p**2) + P * p + Q0 * b)
    )
    j = (
        t * (-(p**3) / 2 - 2 * b**2 + P * p**2 - 2 * Q0 * p * b + m * Q0 - n + D0 * p)
        - A0 * p
    )
    rp = sp.Poly(sp.cancel(sp.resultant(f, j, b) / p**2), p)
    fd = sp.cancel(p**3 * f.subs(b, d / p))
    jd = sp.cancel(p**2 * j.subs(b, d / p))
    rd = sp.Poly(sp.cancel(sp.resultant(fd, jd, p) / d**8), d)
    for poly in (rp, rd):
        assert poly.degree() == 13 and poly.discriminant() and poly.eval(0)
        assert poly.count_roots(-sp.oo, sp.oo) == 5
    assert rp.LC() == sp.Rational(9 * y, 4)
    assert rd.LC() == sp.Rational(243, 2) and rd.eval(m) == 2 * y**2 * A0**6 * m
    assert all(rd.eval(d0) for d0 in (sp.Rational(-m, 3), sp.Rational(m, 9)))
    assert sp.gcd(f.subs(b, 0), j.subs(b, 0)) == 1
    print("two squarefree degree-13 eliminants, both with five real roots in test")


if __name__ == "__main__":
    assert __debug__
    test_resultants()
