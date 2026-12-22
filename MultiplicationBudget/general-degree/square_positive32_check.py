"""Degree-32 signs for Q^4 + A Q^2 + D, A > 0. Depends on square_zero32.py."""

from math import comb

import sympy as s
from flint import fmpq, fmpq_mpoly_ctx

import square_zero32 as raw

j, a, h, rho = s.symbols("j a h rho")
u = s.symbols("u")
b, c, w, x, y, z, A, D, t = s.symbols("b c w x y z A D t")
Y, Z, V = s.symbols("Y Z V")
params = (j, a, h, rho)
ctx = fmpq_mpoly_ctx.get(tuple(map(str, params)))
JJ, AA, HH, RR = ctx.gens()
ONE = ctx.constant(1)
H = -2 * JJ**2 - HH - 1 - 2 * AA
K0 = 6 * JJ**2 + HH + 3 * ONE / 2
R0 = JJ * (4 * JJ**2 + 2 * HH + 3)
V0 = K0 * H**2 - R0**2


def expr(p):
    return s.Add(
        *(
            s.Rational(str(v))
            * s.prod(k ** int(e) for k, e in zip(params, idx, strict=True))
            for idx, v in p.terms()
        )
    )


def deriv(Q):
    labels = [raw.b0, raw.c0, raw.h, raw.x0, raw.y0, raw.z0]
    syms = [raw.j, raw.g, raw.alpha, raw.rho, raw.f, raw.d, raw.W, raw.V, *labels]
    zeros = dict.fromkeys([*raw.layer2, raw.eta], 0)
    keycols = [(3, 0, *[0] * 6), (1, 1, *[0] * 6), (0,) * 8] + [
        tuple(int(i == k) for k in range(8)) for i in range(2, 8)
    ]

    def reduce(P, fden=0, target=None):
        terms = s.Poly(P.xreplace(zeros), *syms).terms()
        power = max(g + 3 * m for (_, _, _, _, _, _, g, m, *_), cf in terms)
        data = {}
        for (jj, gg, al, dd, ff, di, ww, vv, *lab), cf in terms:
            x = (
                fmpq(str(cf))
                * JJ**jj
                * (HH / 2 - AA) ** gg
                * HH**al
                * RR**dd
                * H ** (power - ww - 3 * vv)
                * R0**ww
            )
            for k in range(vv + 1):
                key = ff + ww + 2 * k - fden, di + vv - k, *lab
                inc = x * comb(vv, k) * (R0 * H**2) ** (vv - k) * V0**k
                data[key] = data.get(key, ctx.constant(0)) + inc
        data = {k: v for k, v in data.items() if v}
        if target is not None:
            fac = H ** (power - target)
            for k, v in data.items():
                data[k], rem = divmod(v, fac)
                assert not rem
            power = target
        assert all(key in keycols for key in data)
        return power, [data.get(key, ctx.constant(0)) for key in keycols]

    data = [reduce(Q[i], int(i == 1)) for i in (4, 5, 1, 6)]
    p, tt = reduce(2 * (raw.W * Q[8] - raw.V * Q[9]), 3, 3)
    assert not any(tt[:2] + tt[3:])
    p, be = reduce(Q[9], 1)
    assert not any(be[:2] + be[3:])
    beta = be[2]
    first, third = data[0][1], data[1][1]

    def det(x, y):
        return x[0] * y[1] - x[1] * y[0]

    K = det(first, third)
    solved = []
    for power, x in data[2:]:
        denominator = K * H**power
        num = [
            K * x[i] - det(x, third) * first[i] - det(first, x) * third[i]
            for i in range(2, 9)
        ]
        fac = denominator
        for w0 in num:
            fac = fac.gcd(w0)
        solved.append(([v // fac for v in num], denominator // fac))
    print(
        "Raw row powers",
        [d[0] for d in data],
        "beta",
        p,
        "K powers",
        data[0][0] + data[1][0],
    )
    return tt[2], K, beta, p, solved


def compact(P, degree):
    # s=j^2, a=u/(1+u). Clear the indicated power of 1+u.
    out = {}
    for (jj, aa, al, rr), v in P.terms():
        assert jj % 2 == 0 and not rr and aa <= degree and jj // 2 + al <= degree
        for i in range(aa, degree + 1):
            key = (i, jj // 2, al)
            out[key] = out.get(key, 0) + v * comb(degree - aa, i - aa)
    return out


def positivity(T, K, beta, p):
    assert p == 1 and all(v > 0 for _, v in beta.terms())
    assert beta.to_dict()[(2, 0, 0, 0)] == 1
    m = compact(T, 4)
    assert all(
        v >= 0 if i == 4 else v <= 0 for (i, k, h0), v in m.items() if i in (4, 0)
    )
    assert m[(0, 1, 0)] < 0 and m[(4, 0, 0)] > 0
    for i in (1, 2):
        for v in range(5):
            for w in range(5 - v):
                d = m.get((i + 1, v, w), 0) - m.get((i, v, w), 0)
                if i == 1 and w == 0 and v <= 2:
                    d -= (30, -48, 120)[v]
                assert d >= 0
    D, rem = divmod(K, H**3)
    assert not rem
    n = compact(D, 6)
    for (i, v, w), cf in m.items():
        for a0, s0, factor in [(2, 0, 3), (0, 1, -2), (0, 2, -2)]:
            k = (i + a0, v + s0, w)
            n[k] = n.get(k, 0) + factor * cf
    assert len(n) == 196 and min(n.values()) == fmpq(3, 2)
    print(
        "Descartes signs, beta < 0 and K certificate",
        len(n),
        "terms, minimum",
        min(n.values()),
    )


def finite(T, solved):
    def cut(P):
        return s.Poly(expr(P).subs({h: 0, rho: 0}), a, j, domain="QQ")

    F = cut(T)
    for (row, _), target in zip(solved, [133, 128], strict=True):
        P = cut(row[0])
        P = P.exquo(P.gcd(cut(H**24 * JJ**2)))
        lin, r0 = F.subresultants(P)[-2:]
        assert lin.degree(a) == 1
        c0, c1 = [s.Poly(lin.as_expr().coeff(a, i), j) for i in (0, 1)]
        R = s.Poly(r0.as_expr(), j, domain="QQ")
        assert R == F.resultant(P)
        found = []
        for (lo, hi), m0 in R.intervals(eps=s.Rational(1, 10**6)):
            if hi <= 0:
                continue
            assert lo > 0 and c0.count_roots(lo, hi) == c1.count_roots(lo, hi) == 0
            if c0(lo) * c1(lo) < 0:
                assert m0 == 1 and target < 1000 * lo <= 1000 * hi < target + 1
                found.append(target)
        assert found == [target]
        print("Unique positive-branch cut, floor(1000 j)", target)


def origin(T, solved):
    assert (
        s.factor(
            expr(T).subs(j, 0)
            - a * (2 * h + 3) * (2 * a + h + 1) ** 2 * (4 * a + 2 * h + 1)
        )
        == 0
    )
    C = 2 * h + 1
    P = 2 * h**2 + 2 * h + 1 - 8 * rho
    tests = [
        [
            3 * C**2 / 16,
            0,
            -(C**2) / (4 * (h + 1)),
            0,
            (2 * h - 1) / 2,
            0,
            -(2 * h + 3) / (h + 1),
        ],
        [
            0,
            -(2 * h + 3) * P / 16,
            0,
            (4 * h**2 + 10 * h + 1) * P / (16 * C),
            0,
            -(h + 2) * P / (2 * C),
            0,
        ],
    ]

    def at(P, j0):
        return s.Add(
            *(
                s.Rational(str(v)) * h**k * rho**r
                for (i, m, k, r), v in P.terms()
                if i == j0 and not m
            )
        )

    for idx, ((row, den), target) in enumerate(zip(solved, tests, strict=True)):
        d0 = at(den, 0)
        assert d0 and all(i % 2 == 0 for (i, _, _, _), v in den.terms())
        assert (
            s.cancel(at(row[0], 1) / d0).subs({h: 0, rho: 0})
            == [s.Rational(3, 16), -s.Rational(3, 8)][idx]
        )
        for k, (cf, e) in enumerate(zip(row, target, strict=True)):
            assert all((i + k) % 2 == 1 for (i, _, _, _), v in cf.terms())
            assert s.cancel(at(cf, 1 - idx) - d0 * e) == 0
            if idx == 0 and k % 2:
                assert at(cf, 0) == 0
    print("Two origin functions and global parity, including B odd columns in (j^2,a)")


def section(item, jp, tp, degree, root, second=False, exception=False):
    # j=R^jp and t=u R^tp. Extract only terms of interest in R.
    row, den = item
    if exception:

        def reduce(P):
            acc = {}
            for (m0, m1, m2, m3), v in P.terms():
                key = m0, m1, m2 + 2 * m3, 0
                acc[key] = acc.get(key, 0) + v / 4**m3
            return ctx.from_dict(acc)

        row = [reduce(v) for v in row]
        den = reduce(den)

    def terms(polys):
        for k, P in enumerate(polys):
            for (i, n, m, q), v in P.terms():
                d0 = k + 2 * m + 4 * q
                yield jp * i + tp * d0, k, n, m, q, d0, v

    den_terms = list(terms([den]))
    top = max(item[0] for item in den_terms)

    def level(items, d, mult):
        return s.Add(
            *(
                mult[k]
                * s.Rational(str(v))
                * root**n
                * A**m
                * (V + A**2 / 4) ** q
                * u**d0
                for i, k, n, m, q, d0, v in items
                if i == d
            )
        )

    den0 = s.factor(level(den_terms, top, [1]))
    assert den0 != 0
    assert all(n == 0 for i, _, n, *_ in den_terms if i == top)
    num_terms = list(terms(row))
    assert max(v[0] for v in num_terms) == top + degree
    labels = [1, b, c, w, x, Y + A * w / 2, Z + A * x / 2]

    def coeff(deg):
        return s.factor(s.cancel(level(num_terms, top + deg, labels) / den0))

    if second:
        assert not any(i == top - 1 for i, *_ in den_terms)
        return coeff(degree), coeff(degree - 1)
    return den0, coeff(degree)


def infinity(T, solved):
    top = s.Add(
        *(
            s.Rational(str(v)) * j**i * a**m * h**k
            for (i, m, k, r0), v in T.terms()
            if i + 2 * k == 8
        )
    )
    assert (
        s.expand(top - 4 * (h + 2 * j * j) ** 3 * (a * (h + 2 * j * j) - 2 * j * j))
        == 0
    )
    B, L = solved
    den0, b3 = section(B, 1, -1, 3, 1)
    assert den0 == 32768 and s.expand(b3 - 4 * (b * u - 3)) == 0
    assert s.expand(section(L, 1, -1, 3, 1)[1] - s.Rational(45, 2) + 9 * b * u) == 0
    b9, b8 = section(B, 2, 1, 9, 1, True)
    l9, l8 = section(L, 2, 1, 9, 1, True)
    Q = 2 * V * u**4 + 9
    assert s.expand(b9 - 4 * u * (b - Y * u**4)) == 0
    assert s.expand(l9 + Q * b9 / 4) == 0
    assert s.expand(b8 + u**2 * (15 * A + 4 * Z * u**4 - 20 * c) / 2) == 0
    assert (
        s.expand(l8 + Q * b8 / 4 + u**2 * Q * (3 * A - 4 * c + 4 * Z * u**4) / 8) == 0
    )
    print("Middle coefficients", b9, b8, l9, l8)
    root = 2 / (2 + A * u * u)
    den0, b7 = section(B, 1, 1, 7, root)
    assert (
        den0 == 256 * (2 + A * u * u) ** 7
        and s.expand(b7 + 2 * u**5 * (2 * Y + Z * u)) == 0
    )
    assert section(L, 1, 1, 9, root) == (-256 * (2 + A * u * u) ** 6, 2 * V * Y * u**9)
    assert (
        s.expand(
            section(L, 1, 1, 7, root, exception=True)[1]
            - Y * u**5 * (18 - A * u * u) / 2
        )
        == 0
    )
    print(
        "Small and large scales, V=0 specialization and leading compact denominators verified"
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    Q = raw.rows()
    raw.check_rows(Q)
    T, K, beta, p, solved = deriv(Q)
    positivity(T, K, beta, p)
    finite(T, solved)
    origin(T, solved)
    infinity(T, solved)
    print("PASS")
