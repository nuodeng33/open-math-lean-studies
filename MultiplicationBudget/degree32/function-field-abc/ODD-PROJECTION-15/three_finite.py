"""THREE-FINITE. Exact high identities, scaled determinant pivots and finite centres."""

import sys

import sympy as s
from flint import nmod_mat as Mat
from flint import nmod_poly as Poly

import check as model
import four as flags

if not __debug__:
    raise RuntimeError("Enable assertions")


def high_identity():
    A, d, r, c, x, y, eta, V = (
        model.A,
        model.d,
        model.r,
        model.c,
        model.x,
        model.y,
        model.eta,
        model.V,
    )
    one = s.S.One
    zero = s.S.Zero
    Y = [one, zero, *V[2:]]
    D, k, ell, T, F, G = model.high(eta, Y, x, y)
    j = T[4] - d - A * k

    def theta(i):
        return T[12 - i] - sum(
            t * D[8 - i + j0]
            for t, j0 in [(one, 4), (k, 2), (ell, 1), (j, 0)]
            if 0 <= i - j0 <= 8
        )

    e, b, g = map(theta, (6, 5, 3))
    assert not s.expand(e + 2 * F.diff(y))
    assert not s.expand(b + 2 * F.diff(r))
    assert s.expand(F.diff(r, y)) == s.Rational(3, 4)
    assert not F.diff(r, 2) and not F.diff(y, 2) and not F.has(c)
    for poly, bound in (
        (F.diff(y).subs(r, 0), 2),
        (F.diff(r).subs(y, 0), 1),
        (F.subs({r: 0, y: 0}), 3),
    ):
        assert s.degree(poly, x) <= bound
    sigma = G.diff(c)
    assert not s.expand(2 * sigma + g + (ell - x) * e + (k - A) * b)
    assert sigma.diff(c) == 0
    gamma = (4 * A - V[2]) / 2
    assert not s.expand(sigma.diff(y) + 3 * gamma / 2)
    beta = (4 * x - V[3]) / 2
    tau = s.expand(sigma - beta * e - gamma * b)
    assert not tau.has(r, y, c)
    assert not s.expand(G.diff(y, 2) - 3 * (V[3] - 4 * x) / 4)
    assert not s.expand(T[14].diff(c) + e / 2)
    assert not s.expand(T[15].diff(c) + b / 2)
    assert not s.expand(T[14].diff(y, 2) - s.Rational(3, 4))
    assert not s.expand(T[15].diff(y, 2))
    assert not s.expand(T[5] - D[5] - A * ell - x * k)
    assert not s.expand(A * T[3] - T[5] + D[5].subs(x, 0))
    assert all(
        not s.expand(T[12 - i].diff(c) + z / 2)
        for i, z in enumerate((j, ell, k, zero, one, *([zero] * 8)))
    )
    K = s.expand(e * b - 3 * F)
    assert not K.has(r, y, c) and s.degree(K, x) <= 3 and s.degree(tau, x) <= 3
    print("General high identities OK")


def check_limits():
    X, A, x, d, k, ell, j, e, b, r, y, q, z, chi = s.symbols(
        "X A x d k ell j e b r y q z chi"
    )
    L = X**4 + k * X**2 + ell * X
    D = X**8 + A * X**6 + x * X**5 + d * X**4 + chi * X**3 + r * X**2 + y * X
    p = x + ell
    w = chi + A * ell + x * k
    delta = p * x * e + (A * p - w) * b

    def co(P, i):
        return s.expand(P).coeff(X, i)

    def vanishes(P):
        assert s.cancel(P) == 0

    def solve(H):
        v4 = co(H, 16)
        v1 = co(H, 13) - p * v4
        v2 = (co(H, 11) - (A + k) * v1 - w * v4) / p
        A14 = co(H, 14) - (A + k) * v4 - v2
        return v4, v1, v2, A14

    # First scaling, t=1/c.
    K = L + j
    rem = s.symbols("u0:7")
    M0 = D * K + sum(a * X**i for i, a in enumerate(rem))
    N0 = q * D + s.Symbol("s1") * X + s.Symbol("s2") * X**2
    Mt = z - K / 2
    E = e * X**2 + b * X
    Nt = q + (z * L + E / 2) / q
    raw = D * (Nt**2 - Mt**2) + 2 * (N0 * Nt - M0 * Mt)
    top = D * (3 * L**2 / 4 + (z * L + E / 2) ** 2 / q**2)
    for i in (16, 14, 13, 11):
        vanishes(co(raw - top, i))
    v4, v1, v2, A14 = solve(top)
    vanishes(v4 - 3 * s.Rational(1, 4) - z**2 / q**2)
    vanishes(v1 - ell * v4 - b * z / q**2)
    vanishes(v2 - k * v4 - e * z / q**2 - e * b / (2 * p * q**2))
    vanishes(A14 + b * e / (2 * p * q**2))
    a1 = -2 * (D * Nt + N0) + 2 * z * (M0 + N0) / q
    a2 = -2 * Nt + 2 * z * (Mt + Nt) / q
    for i in (16, 14, 13, 11):
        vanishes(co(a1, i))
    for i in (8, 5, 3):
        vanishes(co(a2, i))
        vanishes(co(Mt + Nt, i))
    vanishes(co(a1, 9) + b / q)
    vanishes(co(a1, 7) + (A * b + x * e) / q)
    vanishes(p * co(a1, 7) - w * co(a1, 9) + delta / q)
    low = (Nt + Mt) * (Nt - Mt - v4 * X**4 - v1 * X - v2 * X**2)
    for i in (8, 5, 3):
        term = co(low, i)
        for h in (e, b):
            vanishes(term.subs({z: q / 2, h: 0}))
            vanishes(term.diff(z).subs({z: q / 2, h: 0}))
    # Second scaling, t=1/y with c bounded.
    alpha = -s.Rational(3, 8)
    Ny = (z * L + alpha * X**2) / q
    v4, v1, v2, A14 = solve(D * Ny**2)
    vanishes(v4 - z**2 / q**2)
    vanishes(v1 - ell * v4)
    vanishes(v2 - k * v4 - 2 * alpha * z / q**2)
    vanishes(A14)
    for i in (16, 14, 13, 11, 9, 7):
        prod = D * Ny**2 if i >= 11 else X * Ny**2
        vanishes(co(prod, i).subs(z, 0))
    print("Two scaled lead blocks, double roots and degree-14 cancellations verified.")


P = 1000003
X = Poly([0, 1], P)
ONE = Poly([1], P)
ZERO = Poly([], P)
half = pow(2, -1, P)
third = pow(3, -1, P)
Y = [i * i + 1 for i in range(31)] + [0, 1]


def check_centres():
    A, d, q = 1, 2, 4
    p = (Y[29] - X) * half
    ell = (Y[29] - 3 * X) * half
    k = (Y[30] - 3 * A) * half % P
    chi = (
        (5 * A * X - A * Y[29] - X * Y[30]) * half
        + Y[27] * third
        - Y[30] * Y[29] * third * half
    )
    alpha = -chi[0]
    beta = (4 * X - Y[29]) * half
    gamma = (4 * A - Y[30]) * half % P

    def product(u, v):
        out = [ZERO] * (len(u) + len(v) - 1)
        for i, a in enumerate(u):
            for j, b in enumerate(v):
                out[i + j] = out[i + j] + a * b
        return out

    def high_rows(r, y, c):
        D = [ONE, ZERO, A * ONE, X, d * ONE, chi, r * ONE, y * ONE, c * ONE]
        D3 = product(product(D, D), D)
        T = [ONE]
        T2 = [ONE]
        for i in range(1, 18):
            u = (
                Y[32 - i]
                + (q * q * D3[i - 8] if i >= 8 else ZERO)
                - sum(D[j] * T2[i - j] for j in range(1, min(8, i) + 1))
            )
            T2.append(u)
            T.append((u - sum(T[j] * T[i - j] for j in range(1, i))) * half)
        return T[13], T[17] + k * T[15] + ell * T[14]

    const, G0 = high_rows(0, 0, 0)
    u = high_rows(0, 1, 0)[0] - const
    v = high_rows(1, 0, 0)[0] - const
    kappa = 4 * u * v - 3 * const
    tau = high_rows(0, 0, 1)[1] - G0 + 2 * beta * u + 2 * gamma * v
    J = alpha * beta - gamma * X * p
    Omega = kappa * J**2 + alpha * X * p * tau**2

    def coprime(g, h):
        assert g.gcd(h) == ONE

    assert kappa.degree() == tau.degree() == 3 and Omega.degree() == 8
    assert alpha and gamma
    coprime(kappa * Omega, (kappa * Omega).derivative())
    coprime(kappa * Omega, beta * X * p * tau * J)
    marks = {}
    for name, m, e0, b0, L in [
        ("sp", kappa, -tau, ZERO, beta),
        ("uv", kappa, ZERO, -tau, gamma * ONE),
        ("ds", Omega, -alpha * tau, X * p * tau, J),
    ]:
        h, inv, _ = L.xgcd(m)
        assert h == ONE
        e = e0 * inv % m
        b = b0 * inv % m
        R = -(e + 2 * u) * 2 * third % m
        y = -(b + 2 * v) * 2 * third % m
        F, g = high_rows(R, y, 0)
        assert not F % m and not (high_rows(R, y, 1)[1] - g) % m
        coprime(m, g)
        delta = X * p * e + alpha * b
        if name == "sp":
            assert not b
            coprime(m, e * delta)
        if name == "uv":
            assert not e
            coprime(m, b * delta)
        if name == "ds":
            assert not delta % m
            coprime(m, e * b)
        print(name, "count", m.degree(), "x polynomial", m / m.leading_coefficient())
        n = m.degree()
        marks[name] = Mat(
            [
                [int(z[j]) for j in range(n)]
                for z in (R.left_shift(i) % m for i in range(n))
            ],
            P,
        ).charpoly()
    x0 = Y[29] * pow(4, -1, P) % P
    r0 = -int(u(x0)) * 4 * third % P
    assert int(p(x0)) and x0 and gamma and kappa(x0)
    assert int(high_rows(r0, 0, 0)[0](x0))
    print("un x,r", x0, r0)
    marks["un"] = X - r0
    return marks


def exact_marked(marks):
    """Optional check of the exact orders at all 29 marked planar points."""
    import three_bound as previous

    _, _, S, N, _, P8, P14, _ = previous.data2()
    sn = previous.resultant(S, N, 22)
    repeated = sn.gcd(sn.derivative())
    reduced = sn // repeated
    marks["sn"] = reduced // reduced.gcd(repeated)
    marks["sn"] = marks["sn"] / marks["sn"].leading_coefficient()
    assert marks["sn"].degree() == 14
    orders = {"un": 3, "sp": 6, "ds": 12, "uv": 1059, "sn": 117}
    all_marks, power = ONE, ONE
    for label, exponent in orders.items():
        all_marks = all_marks * marks[label]
        power = power * marks[label] ** exponent
        print(label, "r polynomial", marks[label])
    assert all_marks.degree() == 29 and all_marks.gcd(all_marks.derivative()) == ONE
    assert power.degree() == 4932
    C = previous.resultant(P8, P14, 12155)
    rest, remainder = divmod(C, power)
    assert not remainder and rest.gcd(all_marks) == ONE
    assert rest.degree() == 5427 and rest.gcd(rest.derivative()) == ONE
    print("Exact multiplicities at the 29 marked r values verified.")


def weight_bounds():
    c = flags.matrix_bounds((0, 0, 1))
    y = flags.matrix_bounds((0, 1, 0))
    for scale, table in ((1, c), (2, y)):
        for j, power in zip((0, 1, 2, 4, 5), (1, 4, 4, 3, 4), strict=True):
            assert max(v + i * scale for i, v in enumerate(table[j])) <= power * scale
    print("Both scaled blocks have polynomial coefficient bounds.")


if __name__ == "__main__":
    assert s.isprime(P)
    high_identity()
    weight_bounds()
    check_limits()
    marks = check_centres()
    ds, sp = marks["ds"].degree(), marks["sp"].degree()
    extra = 1 * 3 + sp * 2 * 3 + ds * 4 * 3 + sp * 2 * 3
    assert extra == 135
    assert 4797 + extra == 4932
    print(
        "Additional intersection multiplicity >=",
        extra,
        "finite total >=",
        4797 + extra,
    )
    if "--exact" in sys.argv:
        exact_marked(marks)
