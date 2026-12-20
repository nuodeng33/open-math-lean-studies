"""Real sheet degrees for the A projection, checked in rational polynomial rings."""

import sympy as sp
from common_projection import make_rows
from fourteen import V, a, b, change, ctx, dd, jj, pp, zero

if not __debug__:
    raise RuntimeError("Run with assertions.")

f, D, A, N, P5, P3, _, _, _ = make_rows()
c, r, pd, bb, t, g, v = sp.symbols("c r P B t g v")


# Retain independent p, beta, T in slots jj,pp,dd of the original ring.
def transform(f):
    return change(
        f,
        {20: pp + 4 * b, 21: jj + 4 * a, 18: dd + 3 * a * pp + 3 * b * jj + 12 * a * b},
    )


def top(poly, wt):
    def weight(m):
        return m[1] + m[2] + m[3] + 2 * m[4] + 3 * m[42]

    assert max(weight(m) for m in poly.monoms()) == wt
    q = transform(
        ctx.from_dict({m: e for m, e in poly.to_dict().items() if weight(m) == wt})
    )
    assert all(
        not d or j in [1, 2, 3, 4, 5, 42, 43, 44, 45] for j, d in enumerate(q.degrees())
    )
    return sp.expand(
        sum(
            sp.Rational(int(z.p), int(z.q))
            * pd ** m[1]
            * (bb * r * t**2 / 2) ** m[2]
            * t ** m[3]
            * g ** m[4]
            * (c * bb) ** m[5]
            * v ** m[42]
            * (r * pd * bb) ** m[43]
            * bb ** m[44]
            * pd ** m[45]
            for m, z in q.to_dict().items()
        )
    )


def angular():
    dx, ax, nx, P, Q = [
        top(pol, w) for pol, w in [(D, 1), (A, 3), (N, 4), (P5, 5), (P3, 5)]
    ]
    assert (
        sp.expand(
            dx
            - 2
            * bb**2
            * pd
            * (-12 * c**2 - 4 * c + (2 * c + r) * r * t**2 - 2 * (3 * c + 1) * r * t)
        )
        == 0
    )
    # D is also needed away from the conic at infinity.
    from fourteen import L, S, U, W

    p = S[14] - 4 * a
    T = f.derivative(3).derivative(3)
    assert D == -8 * b * (S[13] - b) * U + 4 * (2 * b * p + T) * W - 4 * (
        S[13] - b
    ) * f.derivative(3)
    assert not D.derivative(3).derivative(3) and L == V[3]
    ans = []
    for z, d in [(P, 5), (Q, 6)]:
        pol = sp.expand(
            sum(
                coeff * ax**i * nx**j * dx ** (2 - i - j)
                for (i, j), coeff in sp.Poly(z, g, v).terms()
            )
            / (pd**3 * bb**d * t**4)
        )
        assert pol.free_symbols <= {t, c, r}
        ans.append(sp.Poly(pol, t))
    return ans


def corner(tidx):
    # Keep only the pure fifth transverse powers U^5 or W^5, with L^0 and L^1.
    def needed(poly, w):
        d = {}
        for m, coef in poly.to_dict().items():
            i, j, k, g0, n = m[1], m[2], m[3], m[4], m[42]
            if (j if tidx == 0 else i) or k > 1 or i + j + k + 2 * g0 + 3 * n < w - 2:
                continue
            key = (i + j, k, g0, n)
            d.setdefault(key, {})[(*m[:1], 0, 0, 0, 0, *m[5:42], 0, *m[43:])] = coef
        return {ks: ctx.from_dict(z) for ks, z in d.items()}

    def ml(d, e):
        out = {}
        for (i, k), x in d.items():
            for (j, l), y in e.items():
                if i + j <= 5 and k + l <= 1:
                    out[i + j, k + l] = out.get((i + j, k + l), zero) + x * y
        return out

    d0, a0, n0 = [
        {(i, k): x for (i, k, _, _), x in needed(pol, w).items()}
        for pol, w in [(D, 1), (A, 3), (N, 4)]
    ]
    out = []
    for z in [P5, P3]:
        res = {}
        for (i, k, g0, n), value in needed(z, 5).items():
            parts = {(i, k): value}
            for other in [a0] * g0 + [n0] * n + [d0] * (2 - g0 - n):
                parts = ml(parts, other)
            for (h, j), val in parts.items():
                if h == 5:
                    res[j] = res.get(j, zero) + val
        out.append(tuple(transform(res[x]) for x in (1, 0)))
    return out


def leading_corner(z):
    assert all(not d or i in (5, 43, 44, 45) for i, d in enumerate(z.degrees()))
    return sp.expand(
        sum(
            sp.Rational(int(w.p), int(w.q))
            * (c * bb) ** m[5]
            * (r * pd * bb) ** m[43]
            * bb ** m[44]
            * pd ** m[45]
            for m, w in z.to_dict().items()
        )
    )


def verify():
    X, Y = angular()
    assert X.degree() == Y.degree() == 7
    h = 48 * c**3 + 176 * c**2 + 149 * c + 36
    for side in range(2):
        (B1, C1), (B2, C2) = corner(side)
        CB = C1 * B2 - B1 * C2
        assert all(
            not n or j in (5, 6, 14, 16, 17, 19, 43, 44, 45)
            for j, n in enumerate(CB.degrees())
        )
        if not side:
            A1 = bb**5 * X.TC()
            A2 = bb**6 * Y.TC()
            expected = -512 * bb**11 * c**4 * (3 * c + 1) ** 3 * h
            assert (
                CB.derivative(16)
                == -16384 * pp * (4 * b + pp) * (3 * b + pp) ** 2 * b**6
            )
        else:
            A1 = pd**3 * bb * X.LC() / (r / 2) ** 4
            A2 = pd**3 * bb**2 * Y.LC() / (r / 2) ** 4
            expected = -1024 * pd**5 * bb**4 * c * (2 * c + r) ** 3
            assert CB.derivative(14) == 1024 * jj * b**2 * (2 * b * jj + dd) ** 2
        assert (
            sp.cancel(A1 * leading_corner(B2) - A2 * leading_corner(B1) - expected) == 0
        )

    low, high = sp.Rational(-13, 5), sp.Rational(-5, 2)
    ratio = sp.Rational(3, 5)
    for zz in (8 * c**2 + 7 * c * ratio + ratio, 2 * c + ratio):
        assert not sp.Poly(zz, c).count_roots(low, high)
    assert (8 * c**2 + 7 * c * ratio + ratio).subs(c, high) > 0
    assert sp.Poly(h, c).count_roots(low, high) == 1
    assert h.subs(c, low) < 0 < h.subs(c, high)
    f1, f2 = (sp.Poly(x.as_expr().subs(r, ratio), t) for x in (X, Y))
    resultant = sp.Poly(f1.resultant(f2), c)
    assert resultant.degree() == 53 and not resultant.count_roots(low, high)
    assert not sp.Poly(f2.LC(), c).count_roots(low, high)
    f1, f2 = (sp.Poly(x.as_expr().subs(c, high), t) for x in (f1, f2))
    assert f2.degree() == 7 and f2.gcd(f2.diff()).degree() == 0
    signs = []
    for (x, y), multiplicity in f2.intervals(eps=sp.Rational(1, 10000)):
        assert (
            multiplicity == 1
            and not f1.count_roots(x, y)
            and not f2.diff().count_roots(x, y)
        )
        signs.append(sp.sign(f1.eval(x) * f2.diff().eval(x)))
    assert signs == [1, 1, 1, 1, -1]
    print("Degree-53 resultant nonzero on [-13/5,-5/2]. Crossing signs", signs)
    print(
        "Both corner determinants and both independent coefficient derivatives verified."
    )


if __name__ == "__main__":
    verify()
