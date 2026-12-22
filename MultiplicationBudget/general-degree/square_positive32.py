"""Negative branch for (Q^4+A Q^2+D)^2 with A positive. Exact checks."""

from itertools import pairwise, product
from math import comb, factorial

import sympy as sp
from flint import fmpq, fmpq_mpoly_ctx

from negative_a32 import acontrols

ring = fmpq_mpoly_ctx.get(("j", "alpha", "a", "rho"), ordering="lex")
j, al, a, rho = ring.gens()
s = j * j
H = -2 * a - 2 * s - al - 1
g = al / 2 - a
rn = j * (4 * s + 2 * al + 3)
kn = 6 * s + al + fmpq(3, 2)
vn = kn * H * H - rn * rn
J, L, E, R = sp.symbols("j L e rho")
defs = (J, L, E, R)


def sym(poly):
    return sp.Add(
        *(
            sp.Rational(str(v)) * sp.prod(y**k for y, k in zip(defs, mm, strict=True))
            for mm, v in poly.terms()
        )
    )


def divide(p, q):
    u, v = divmod(p, q)
    assert not v
    return u


def system():
    sy, eq = acontrols(square=True)
    sj, sg, f, W, d, V, *slots, b, c, tau, x, y, z, alpha, eta, rho0 = sy
    nz = {name: 0 for name in slots + [eta]}
    eq = [q.xreplace(nz).expand() for q in eq]

    # Columns C=f^3, G=fd, 1, b,c,w,x,y,z. Here w is tau.
    def row(q, shift, h):
        q = sp.Poly(q, sj, sg, alpha, rho0, f, W, d, V, b, c, tau, x, y, z, domain="QQ")
        out = [ring.constant(0) for _ in range(9)]
        exceptional = {}
        for (nj, ng, na, np, nf, nw, nd, nv, *lab), co in q.terms():
            fac = fmpq(str(co)) * j**nj * g**ng * al**na * rho**np
            for k in range(nv + 1):
                r = nw + nv - k
                y1 = nd + nv - k
                y2 = nf + nw + 2 * k - shift - y1
                assert y2 % 3 == 0
                col = [y2 // 3, y1, *lab]
                if min(col) < 0 or sum(col) > 1:
                    key = tuple(col)
                    exceptional[key] = exceptional.get(key, 0) + fac * comb(
                        nv, k
                    ) * rn**r * vn**k * H ** (12 - r - 3 * k)
                    continue
                index = col.index(1) if any(col) else 2
                if index >= 2 and any(col):
                    index += 1
                power = r + 3 * k
                assert power <= 12
                out[index] += fac * comb(nv, k) * rn**r * vn**k * H ** (12 - power)
        assert not any(exceptional.values())
        return [divide(w, H ** (12 - h)) for w in out]

    assert not any(row(eq[0], 1, 0) + row(eq[2] * f, 0, 0))
    trow = row(2 * (W * eq[9] - V * eq[10]), 3, 3)
    assert not any(trow[:2] + trow[3:])
    T = trow[2]
    beta = row(eq[10], 1, 1)
    assert not any(beta[:2] + beta[3:])
    assert (
        beta[2]
        == H * (-2 * al * a - 4 * s * a - a - 4 * a**2 - 2 * s) - s * (4 * a - 1) ** 2
    )
    # Multiplication by H^h clears the rows already with the following h.
    powers = (4, 5, 5, 6)
    mat = [
        row(eq[i], int(i == 1), h) for i, h in zip((4, 5, 6, 1), powers, strict=True)
    ]
    U, V = mat[:2]
    pivot = U[0] * V[1] - U[1] * V[0]
    K = divide(pivot, H**4)
    data = []
    for m, h in zip(mat[2:], powers[2:], strict=True):
        polys = [
            pivot * m[k]
            - m[0] * (U[k] * V[1] - V[k] * U[1])
            - m[1] * (U[0] * V[k] - U[k] * V[0])
            for k in range(2, 9)
        ]
        den = pivot * H**h
        common = den
        for p in polys:
            common = common.gcd(p)
        data.append(([divide(p, common) for p in polys], divide(den, common)))
    print(
        "Shifted square rows, two vanishing upper equations, angular equation and beta checked."
    )
    return T, K, data


def branch(T):
    i, t = sp.symbols("i t")
    P = sym(T).subs(J**2, i)
    assert not P.has(J, R)
    x = sp.Poly(P, E)
    assert x.degree() == 4
    q = sp.Poly(sum(x.nth(k) * t**k * (1 + t) ** (4 - k) for k in range(5)), t)
    z = [q.nth(k) for k in range(5)]
    good = lambda p: min(sp.Poly(p, L, i).coeffs()) > 0
    assert good(-z[0]) and z[0].subs(i, 0) == 0
    assert good(z[4]) and z[4].subs({L: 0, i: 0}) > 0
    assert good(z[3] - z[2])
    # The part independent of alpha is strictly positive on the real line.
    v = sp.expand(z[2] - z[1])
    lo = v.subs(L, 0)
    assert good(v - lo) and sp.discriminant(lo, i) < 0 and lo.coeff(i, 2) > 0
    assert (
        sp.expand(
            P.subs(i, 0) - E * (2 * L + 3) * (L + 2 * E + 1) ** 2 * (2 * L + 4 * E + 1)
        )
        == 0
    )
    assert P.coeff(i, 4) == 64 * (E - 1)
    print("A unique root in 0<a<1, simple at both angular boundaries.")


def bern(poly, n):
    # Scaled tensor Bernstein coefficients on (a, (s+alpha)/(1+s+alpha), s/(s+alpha)).
    # Entries have a common positive scale. The polynomial has first been
    # divided by (1+s+alpha)^n. This includes s=0 by continuity.
    cube = {ind: 0 for ind in product(range(n + 1), repeat=3)}
    for (i, k, w, v), coeff in poly.terms():
        assert i % 2 == 0 and v == 0 and w <= n
        r = i // 2
        assert r + k <= n and 2 % coeff.q == 0
        for aa in range(w, n + 1):
            for dx in range(r, n - k + 1):
                cube[aa, r + k, dx] += (
                    int(coeff * 2) * comb(n - w, aa - w) * comb(n - r - k, dx - r)
                )
    for key in cube:
        for u in key:
            cube[key] *= factorial(u) * factorial(n - u)
    return cube


def split(tab, ix):
    n = max(t[ix] for t in tab)
    out = [{}, {}]
    for key in tab:
        if key[ix]:
            continue

        def pick(i, key=key):
            return key[:ix] + (i,) + key[ix + 1 :]

        row = [tab[pick(i)] for i in range(n + 1)]
        for t in range(n + 1):
            mul = 1 << (n - t)
            out[0][pick(t)] = mul * row[0]
            out[1][pick(n - t)] = mul * row[-1]
            row = [a + b for a, b in pairwise(row)]
    return out


def pivot_positive(T, K):
    def verify(kt, tt, d):
        if min(kt.values()) > 0:
            return (1, 0, d)
        if max(tt.values()) < 0 or min(tt.values()) > 0:
            return (0, 1, d)
        assert d < 12
        x, y = [
            verify(k, t, d + 1)
            for k, t in zip(split(kt, d % 3), split(tt, d % 3), strict=True)
        ]
        return x[0] + y[0], x[1] + y[1], max(x[2], y[2])

    result = verify(bern(K, 6), bern(T, 4), 0)
    print("Strict K boxes, nonzero T boxes and maximum depth", result)


def axis(data):
    # Leading forms at the j=0 boundary. Alpha is L in the script.
    def zer(p, n=0):
        return sp.Add(
            *(
                sp.Rational(str(v)) * L**k * R**w
                for (i, k, e, w), v in p.terms()
                if i == n and e == 0
            )
        )

    (ur, du), (br, db) = data
    assert zer(db) and zer(du)
    assert all(zer(p) == 0 for p in br)
    sh = 2 * L**2 + 2 * L + 1 - 8 * R
    new = [
        0,
        -sh * (2 * L + 3) / 16,
        0,
        sh * (4 * L**2 + 10 * L + 1) / (16 * (2 * L + 1)),
        0,
        -sh * (L + 2) / (2 * (2 * L + 1)),
        0,
    ]
    even = [
        sp.Rational(3, 16) * (2 * L + 1) ** 2,
        0,
        -((2 * L + 1) ** 2) / (4 * (L + 1)),
        0,
        (2 * L - 1) / 2,
        0,
        -(2 * L + 3) / (L + 1),
    ]
    for p, z in zip(ur, new, strict=True):
        assert sp.cancel(zer(p) / zer(du) - z) == 0
    for p, z in zip(br, even, strict=True):
        assert sp.cancel(zer(p, 1) / zer(db) - z) == 0
    print("All columns at j=0, including the division by j in the second row, passed.")


A, D, b, c, w, x, y, z, t, u = sp.symbols("A D b c w x y z t u")
Y = y - A * w / 2
Z = z - A * x / 2
V = D - A**2 / 4
labs = [1, b, c, w, x, y, z]


def parts(p, weight=1, idx=0):
    # j has weight 'weight' and t weight one. Put t=u when evaluating a form on j=1.
    out = {}
    for (nj, nl, ne, nr), v in p.terms():
        deg = weight * nj + 2 * nl + 4 * nr + idx
        out[deg] = out.get(deg, 0) + sp.Rational(str(v)) * J**nj * L**nl * E**ne * R**nr
    return out


def lead(tgt, den, weight, degree, signs):
    table = {}
    for idx, (label, p) in enumerate(zip(labs, tgt, strict=True)):
        for k, v in parts(p, weight, idx).items():
            table[k] = table.get(k, 0) + label * v * t**idx
    denom = parts(den, weight)
    P = max(denom)
    assert P - 1 not in denom
    sub = {L: A * t**2, R: D * t**4}
    div = denom[P].xreplace(sub)
    if signs == "special":
        sub[R] = A**2 * t**4 / 4
        for k in range(P + degree + 1, max(table) + 1):
            assert sp.expand(table.get(k, sp.S.Zero).xreplace(sub)) == 0
    else:
        assert max(table) == P + degree
    assert div.xreplace({J: 1, t: 0}) != 0
    return [
        sp.cancel(table.get(P + i, sp.S.Zero).xreplace(sub) / div)
        for i in range(degree, degree - 2, -1)
    ]


def global_head(T, data):
    G = L + 2 * J**2
    assert sp.expand(parts(T)[8] - 4 * G**3 * (G * E - 2 * J**2)) == 0
    for p, den in data:
        h0 = parts(den)
        D0 = max(h0)
        assert D0 in (12, 14)
        assert sp.cancel(h0[D0] / G ** (D0 // 2)).is_number
        assert all(k % 2 == 0 for k in h0)
    (ur, du), (br, db) = data
    top = lead(ur, du, 1, 9, "usual")[0]
    assert sp.expand(top - 2 * V * Y * t**9) == 0
    q = lead(ur, du, 1, 7, "special")[0]
    sub = {E: 2 * J**2 / (A * t**2 + 2 * J**2)}
    assert sp.cancel(q.xreplace(sub) - Y * t**5 * (18 * J**2 - A * t**2) / 2) == 0
    top = lead(br, db, 1, 7, "usual")[0]
    assert sp.cancel(top.xreplace(sub) + 2 * J * t**5 * (2 * Y * J + Z * t)) == 0
    for i, p in enumerate(br):
        assert all((nj + i) % 2 == 1 for (nj, nl, ne, nr), co in p.terms())
    assert all(k[0] % 2 == 0 for k in T.monoms())
    # Also check the separate bounds in the sector t=o(j).
    for i, p in enumerate(br):
        co = parts(p)
        assert max(co) == 14 + [5, 4, 3, 4, 3, 2, 1][i]
        f = sp.cancel(co[max(co)] / parts(db)[14])
        val = f.xreplace({E: 2 * J**2 / G})
        expected = [
            sp.Rational(3, 4) * L * J * (L - 10 * J**2),
            4 * J**4 - 4 * L * J**2,
            -J * (L - 10 * J**2),
            2 * L * J**2,
            L * J,
            -4 * J**2,
            -2 * J,
        ][i]
        assert sp.cancel(val - expected) == 0, (i, val, expected)
    print("Outer homogeneous terms and all seven bounds between root scales passed.")


def inner(data):
    (ur, du), (br, db) = data

    # t=u sqrt(j), with j tending to positive infinity.
    def specialize(row):
        return [f.xreplace({J: 1, E: 1, t: u}) for f in row]

    a0, a1 = specialize(lead(ur, du, 2, 9, "usual"))
    b0, b1 = specialize(lead(br, db, 2, 9, "usual"))
    mult = ((A**2 - 4 * D) * u**4 - 18) / 8
    assert sp.expand(a0 - mult * b0) == 0
    assert sp.expand(b0 - 4 * u * (b - Y * u**4)) == 0
    assert sp.expand(b1 - u**2 * (-15 * A - 4 * u**4 * Z + 20 * c) / 2) == 0
    assert (
        sp.expand(a1 - mult * b1 - u**2 * mult * (3 * A - 4 * c + 4 * Z * u**4) / 2)
        == 0
    )
    for (row, den), u0, u1 in zip(
        data, [sp.Rational(45, 2), -12], [-9, 4], strict=True
    ):
        # t=u/j.
        deg = den.degrees()[0]
        val = 0
        for idx, p in enumerate(row):
            assert p.degrees()[0] - idx <= deg + 3
            val += (
                labs[idx]
                * u**idx
                * parts(p, 1)
                .get(deg + 3 + idx, sp.S.Zero)
                .subs({J: 1, E: 1, L: 0, R: 0})
            )
        den0 = parts(den)[deg].subs({J: 1, E: 1, L: 0, R: 0})
        assert sp.expand(val / den0 - u0 - u1 * b * u) == 0
    print(
        "Small and middle roots, including the first surviving middle residual, passed."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    T, K, data = system()
    branch(T)
    pivot_positive(T, K)
    axis(data)
    global_head(T, data)
    inner(data)
    print("PASS")
