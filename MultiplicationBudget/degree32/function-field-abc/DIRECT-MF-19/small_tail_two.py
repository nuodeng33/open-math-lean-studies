"""SMALL-TAIL, Appendix. Four exact equations at the second scale."""

import sympy as sp

if not __debug__:
    raise RuntimeError("Enable assertions.")

d, J, c, o = sp.symbols("d J c o")
B0, B2, B3, B4, B5 = sp.symbols("B0 B2 B3 B4 B5")
u, t, O, b0 = sp.symbols("u t O b0")
a, b = sp.Rational(79664, 10**6), sp.Rational(79665, 10**6)
F = (
    1024 * u**7
    + 2048 * u**6
    + 1872 * u**5
    + 1544 * u**4
    + 1350 * u**3
    + 612 * u**2
    + 105 * u
    - 13
)
T = (256 * u**6 + 512 * u**5 + 468 * u**4 + 246 * u**3 + 54 * u**2 + 37 * u + 13) / (
    128 * u**6 + 320 * u**5 + 282 * u**4 + 110 * u**3 + 23 * u**2 + 32 * u + 13
)


def mul(x, y):
    r = [0] * (len(x) + len(y) - 1)
    for i, xi in enumerate(x):
        for j, yj in enumerate(y):
            r[i + j] += xi * yj
    return list(map(sp.cancel, r))


def rows():
    L = [J, 0, d, 0, 1]
    Q = mul(L, L)
    P = mul(Q, Q)
    R = []
    for i, bi in enumerate([0, 0, B0, 0, B2, B3, B4, B5]):
        r = c * P[i + 8] / 4 - bi + (o if i == 0 else 0)
        R.append(
            sp.cancel(
                (r - 2 * sum(L[k] * R[i - k] for k in range(1, min(4, i) + 1)))
                / (2 * J)
            )
        )
    f = sp.cancel(R[7] / (2 * d))
    R.extend([0, f])
    C = mul(R, R)
    H = mul(Q, mul(L, R)[8:])
    low = {i: sp.factor(C[i] - c * H[i]) for i in (3, 5, 7)}
    p = d**3 - 2 * d * J
    v = sp.factor(R[5] - (d * d + 2 * J) * f)
    h = sp.factor(R[3] + 2 * d**3 * f - 6 * J * d * f)
    k = sp.factor(h - 3 * f * p - 3 * d * v)
    A = sp.factor(2 * d + k / (2 * v))
    B = sp.factor(2 * f + k / (2 * p))
    X = sp.factor(6 * d * f + k * h / (2 * p * v))
    eq = [-c * P[6] / 4 - A * o, low[3] - X * o, low[5] - B * o, low[7]]
    flags = [
        p,
        v,
        h,
        k,
        A,
        B,
        X,
        X + A * f + B * d + 2 * d * f,
        X - A * (f - B) - B * (d - A) + 2 * (d - A) * (f - B),
    ]
    return eq, flags


def sign(expr):
    num, den = sp.cancel(expr.subs(t, T)).as_numer_denom()

    def check(poly):
        q = sp.Poly(sp.rem(poly, F, u), u)
        assert q.count_roots(a, b) == 0 and q.eval(a) and q.eval(b)
        return sp.sign(q.eval(a))

    return check(num) * check(den)


def verify():
    eq, flags = rows()
    sub = {J: u * d**2, B5: t * B3 / (u * d), o: c * d**4 * O, B0: c * d**3 * b0}
    unit = {d: 1, J: u, B3: 1, B5: t / u, c: 1, o: O, B0: b0}
    factors = [c * d**5, B3 * c * d, B3 * c, B3 * c / d]
    factors += [
        d**3,
        B3 / d**2,
        B3 / d,
        B3 / d,
        d,
        B3 / d**4,
        B3 / d**3,
        B3 / d**3,
        B3 / d**3,
    ]
    ff = []
    for raw, factor in zip(eq + flags, factors):
        simple = sp.factor(raw.subs(unit))
        assert simple.free_symbols <= {O, u, t, b0}
        assert not sp.cancel(raw.subs(sub) - factor * simple)
        ff.append(simple)
    print("Powers of d,c,B3 checked. B2,B4 absent.")

    assert F.subs(u, a) < 0 < F.subs(u, b)
    assert sign(t - sp.Rational(104, 100)) == sign(sp.Rational(105, 100) - t) == 1
    assert [sign(v) for v in ff[4:]] == [1, -1, -1, 1, 1, 1, -1, -1, -1]
    assert not ff[0].has(b0) and sign(ff[0].diff(O)) == -1
    assert sp.cancel(ff[0].diff(O, 2)) == 0
    o0 = -ff[0].subs(O, 0) / ff[0].diff(O)
    G, H, I = [sp.factor(q.subs(O, o0)) for q in ff[1:4]]
    assert not G.has(b0) and not H.has(b0)
    for q in (G, H):
        raw_num, raw_den = q.as_numer_denom()
        assert sign(raw_den)
        num, den = sp.cancel(raw_num.subs(t, T)).as_numer_denom()
        assert sp.rem(num, F, u) == 0 and sign(den)
    a1, a2 = G.as_numer_denom()[0], H.as_numer_denom()[0]
    assert sign(a1.diff(u) * a2.diff(t) - a1.diff(t) * a2.diff(u))
    assert sign(I.diff(b0)) == 1 and not I.diff(b0, 2)
    val = -I.subs(b0, 0) / I.diff(b0)
    assert sign(val + sp.Rational(121, 100)) == sign(-sp.Rational(120, 100) - val) == 1
    print(
        "Positive u, positive t, negative b0. Both pivots and full derivative checked."
    )


if __name__ == "__main__":
    verify()
