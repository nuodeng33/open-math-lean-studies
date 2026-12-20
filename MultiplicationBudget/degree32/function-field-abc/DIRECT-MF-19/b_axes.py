"""Exact leading coefficients and critical-axis obstruction for B-AXES."""

import sympy as sy
from b_growth import (
    A,
    B,
    Y,
    Z,
    chi,
    d,
    e,
    head,
    k,
    names,
    normal,
    one,
    potential,
    s,
    sub,
    t,
    u,
    v,
    w,
    zero,
)
from b_growth import l as ell

p = A - 2 * k
q = B - 2 * ell
h = chi - A * ell - B * k + 2 * k * ell


def div(a, b):
    out = []
    for i in range(len(a) - len(b) + 1):
        out.append(a[i] - sum(b[j] * out[i - j] for j in range(1, min(i + 1, len(b)))))
    return out


def mul(a, b):
    return [
        sum(a[j] * b[i - j] for j in range(max(i + 1 - len(b), 0), min(i + 1, len(a))))
        for i in range(len(a) + len(b) - 1)
    ]


V = div(div(Y + [zero] * 6, Z), Z)
S = V[9]
V = V[:8] + [zero]
U = [one, zero, A - k, B - ell, zero]
# h^3 G
QP = div(Y, Z)
V1H = [V[j] * h - (U[j - 4] * S if j >= 4 else zero) for j in range(9)]
G = [a * h**3 - b * h**2 for a, b in zip(QP[:18], mul(V1H, Z))]
for i, x in enumerate(mul(V1H, V1H)[:14]):
    G[i + 4] -= x * S
for i, x in enumerate(Z[:10]):
    G[i + 8] -= x * G[8] if i else zero
for i, x in enumerate(mul(V1H, [G[10], G[11], zero])[:8]):
    y0 = x // h
    assert y0 * h == x
    G[i + 10] -= y0
r6 = G[14] - A * G[12]
r5 = G[15] - B * G[12]
r3 = G[17] - chi * G[12] - ell * r6 - k * r5
wgt = [1, 1, 1, 2, 2, 2, 3, 1]


assert (V1H[2], V1H[3], V1H[5]) == (h * A, h * B, h * chi)
for v0 in [r3, r5, r6]:
    assert max(sum(i * j for i, j in zip(mon, wgt[:-1])) for mon in v0.to_dict()) == 3


def uv(poly):
    return sub(poly, v=v + (A - k) * u, d=d + (B - ell) * u)


U0, U1, U2 = [uv(g0) for g0 in (r3, r5, r6)]
top = [
    (5 * h + 10 * p * q) * u**3
    + 15 * u**2 * (p * d + q * v)
    + 18 * u * v * d
    - 6 * h * u * w,
    5 * q * u**3 + 6 * u**2 * d + 6 * w * d,
    5 * p * u**3 + 6 * u**2 * v + 6 * w * v,
]
for g0, tt in zip((U0, U1, U2), top):
    assert head(g0, wgt[:-1], 3) == tt * h**3
assert sub(head(U1, wgt[:-1], 2), u=zero, d=zero, w=zero) == h**2 * (
    -3 * (B - ell) * v**2 * h - S * e
)
assert sub(head(U2, wgt[:-1], 2), u=zero, v=zero, w=zero) == h**2 * (
    3 * d**2 * h - S * s
)

for f0 in [r3, r5, r6]:
    assert not f0.derivative(6)
    for i in (4, 5):
        assert all(not f0.derivative(i).derivative(j) for j in range(7))
assert r3.derivative(4) == -q * S * h**2 and r3.derivative(5) == -p * S * h**2
assert r5.derivative(4) == 0 and r5.derivative(5) == -S * h**2
assert r6.derivative(4) == -S * h**2 and r6.derivative(5) == 0
f = potential()
ds, de, dt, a, g, P, Q, C, J = normal(f)
assert g.derivative(3) == f.derivative(6).derivative(3) - S * dt.derivative(3)
assert f.derivative(6).derivative(3) == 2 * C
print("cubic, both axes, normalization checks pass")


def weight(m, wt):
    return sum(i * j for i, j in zip(m, wt))


def bound(f0, wt, cap):
    assert all(weight(m, wt) <= cap for m in f0.to_dict())
    return head(f0, wt, cap)


def lift(poly, rev):
    # Normalize both axes to v=large, d=small, B=small flag, ell=cubic coefficient.
    aa, bb = (A + 2 * k, B) if rev else (A, B + 2 * ell)
    f0 = sub(uv(poly), A=aa, B=bb, chi=chi + aa * ell + bb * k - 2 * k * ell)
    return sub(f0, v=d, d=v, s=e, e=s, A=B, B=A) if rev else f0


def equation(rev):
    lo = [3, 4, 2, 6, 7, 5, 9, 0, 0, 0]
    wt = lo[:-1] + [-1]
    vv = [de, ds, dt, a, g, Q, P, C, J] if rev else [ds, de, dt, a, g, P, Q, C, J]
    z = [lift(f0, rev) for f0 in vv]
    for pol, cap, nd in zip(
        z, (7, 6, 9, 0, 13, 15, 16, 6, 22), (0, 0, 1, 0, 1, 2, 2, 0, 3)
    ):
        bound(pol, lo, cap)
        assert all(m[3] <= nd for m in pol.to_dict())
    f4 = 7 * u**4 - 6 * u**2 * w - 3 * w**2
    assert head(z[6], lo, 16) == v * f4
    assert head(z[7], lo, 6) == 3 * u**2 * chi / 2 - 3 * v * d
    assert head(z[8], lo, 22) == B * v * (
        33 * u**6 / 2 - 17 * u**4 * w - 9 * u**2 * w**2 / 2 + w**3
    )
    if rev:
        bound(z[6].derivative(2), lo, 10)
    b0, b1, dt1, _, gv, pv, qv, _, jv = [
        bound(f0, wt, c) for f0, c in zip(z, (7, 5, 9, 0, 12, 14, 16, 6, 21))
    ]
    L = -one if rev else ell
    assert b0 == 3 * u * v and b1 == 3 * u * d + 3 * u**2 * B / 2
    assert dt1 == 3 * u * w - 2 * u**3
    assert (
        gv
        == chi * (3 * u**2 * w - 2 * u**4)
        - 5 * B * u**3 * v
        - 6 * v * d * (u**2 + w)
        + L * v**3
    )
    assert pv == B * u**3 * (4 * u**2 - 5 * w) + d * f4 + 3 * L * v**2 * (u**2 + w)
    assert qv == v * f4
    assert jv == chi * (
        24 * u**7 / 7 - 9 * u**5 * w + 5 * u**3 * w**2 + u * w**3
    ) + B * v * (
        33 * u**6 / 2 - 17 * u**4 * w - 9 * u**2 * w**2 / 2 + w**3
    ) + 8 * d * u * v * (3 * u**4 - u**2 * w - 3 * w**2) + L * v**3 * (
        4 * u**3 / 3 + 8 * u * w
    )
    return t * (2 * s * e + gv) - L * s**3 / 3 + pv * s + qv * e + jv


def certify():
    F = equation(False)
    assert equation(True) == sub(F, l=-one)
    # Symbol-by-symbol multihomogeneity; the column labels are u, v and h.
    degs = {
        "u": (1, 0, 0),
        "v": (0, 1, 0),
        "d": (2, -1, 1),
        "w": (2, 0, 0),
        "s": (1, 1, 0),
        "e": (3, -1, 1),
        "t": (3, 0, 0),
        "chi": (0, 0, 1),
        "B": (1, -1, 1),
        "l": (4, -3, 1),
    }
    for m in F.to_dict():
        assert tuple(
            sum(j * degs[key][i] for j, key in zip(m, names) if j) for i in range(3)
        ) == (7, 0, 1)
    # Partial derivatives are taken before normalization.
    U, X, Y0, W, V, E, T, H, B0, L = sy.symbols("u v d w s e t chi B l")
    G = sy.sympify(
        str(F).replace("^", "**"), locals={key: sy.Symbol(key) for key in names}
    )
    n = {
        U: 1,
        X: 1,
        Y0: sy.Rational(1, 2),
        B0: sy.Rational(-4, 3),
        L: sy.Rational(-20, 9),
        H: 1,
    }
    eq = [sy.factor(G.diff(i).subs(n)) for i in (U, X, Y0, W, T)]
    assert eq[4].expand() == 2 * E * V - sy.Rational(5, 9)
    assert eq[3].subs(W, -1) == -sy.Rational(64, 9)
    assert eq[3].subs(W, -1) - 3 * eq[4].subs({E: 0, V: 0}) == -sy.Rational(49, 9)
    M, b = sy.linear_eq_to_matrix(eq[:4], [E, V, T])
    A0 = M[1:4, :]
    D0 = A0.det()
    z = A0.adjugate() * b[1:4, :]
    # This identity needs no Cramer denominator.
    f0 = M.row_join(b).det()
    f1 = 18 * z[0] * z[1] - 5 * D0**2
    assert sy.degree(f0, W) == 7 and sy.degree(f1, W) == 10
    assert (
        sy.gcd(sy.Poly(f0, W, domain=sy.QQ), sy.Poly(f1, W, domain=sy.QQ))
        .monic()
        .as_expr()
        == W + 1
    )
    print(
        "two axis limits, normalized degrees 7 and 10, gcd w+1, residuals -64/9 and -49/9 PASS"
    )


if __name__ == "__main__":
    certify()
