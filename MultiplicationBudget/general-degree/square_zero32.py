"""The vanishing first layer in the six-product A chart. Python 3.11+, SymPy, python-flint."""

from itertools import pairwise
from math import comb

import sympy as s
from flint import fmpq, fmpq_mpoly_ctx
from flint import fmpq_poly as Poly

names = [
    "l",
    "u",
    "j",
    "g",
    "f",
    "W",
    "d",
    "V",
    "b0",
    "c0",
    "h",
    "x0",
    "y0",
    "z0",
    "alpha",
    "eta",
    "rho",
    "s10",
    "s6",
    "s2",
    "r14",
    "r10",
    "r6",
]
syms = s.symbols(" ".join(names))
l, u, j, g, f, W, d, V, b0, c0, h, x0, y0, z0, alpha, eta, rho, *layer2 = syms


def rows():
    ring = fmpq_mpoly_ctx.get(tuple(names))
    L, U, J, G, F, R, D, M, b, c, w, x, y, z, aa, bb, dd, S10, S6, S2, R14, R10, R6 = (
        ring.gens()
    )
    one = ring.constant(1)

    def div(p, k=0):
        # Polynomial part after division by l^k in the truncated algebra.
        return ring.from_dict(
            {(i - k, m, *r): v for (i, m, *r), v in p.terms() if i >= k and m < 4}
        )

    def slot(p, k):
        return ring.from_dict(
            {(0, 0, *r): v for (i, m, *r), v in p.terms() if m < 4 and 4 * i + m == k}
        )

    def clear(p):
        return p - sum(slot(p, k) * L ** (k // 4) * U ** (k % 4) for k in [0, 1, 2, 4])

    S = (
        L**4
        + aa * L**2
        + bb * L
        + dd
        + U**3 * (3 * L**2 / 2 + b * L + c)
        + U**2 * (S10 * L**2 + S6 * L + S2)
    )
    Y = U**3 * (w * L**3 + x * L**2 + y * L + z) + U**2 * (
        R14 * L**3 + R10 * L**2 + R6 * L
    )
    shift = F * U + D * U**2
    e = L - shift

    def quo(k):
        return sum(comb(k + i - 1, i) * div(S * shift**i, k + i) for i in range(4))

    core = clear(quo(1))
    Z = clear(quo(2))
    T = slot(S - e**3 * quo(3), 11)
    B = slot(S - e**2 * quo(2), 7)
    a0 = -J * T - (B + w) / 2
    hh = a0 - F * M - D * R
    n = hh - 3 * (F * M + D * R)
    P = core + J * Z + M * U**2 * L + R * U * L + hh * U**3
    Q = div(P**2, 4) - aa - 3 * U**3 / 2 - S10 * U**2
    rr = div(P**2 - S * Q + Y)
    assert not div(rr, 4) and not slot(rr, 15)
    N = P + G * e + (D - slot(rr, 14)) * U**2 / 2 + (F - slot(rr, 13)) * U / 2
    Z0 = Q / 2 + G - one / 8
    rr = div(Y - 2 * S * Z0 - Z0**2 + N**2)
    assert not div(rr, 4) and not any(slot(rr, k) for k in (13, 14, 15))
    r12 = slot(rr, 12)
    pi = rr - r12 * core
    rp = pi - slot(pi, 8) * Z
    ps = slot(pi, 8) - J * r12
    ap = slot(rp, 6) - r12 * M
    bp = slot(rp, 5) - r12 * R
    up = slot(rp, 3) - r12 * hh - 3 * F * ap - 3 * D * bp

    def expr(p):
        return s.Add(
            *(
                s.Rational(str(co))
                * s.prod(v ** int(k) for v, k in zip(syms, powers, strict=True))
                for powers, co in p.terms()
            )
        )

    return list(
        map(
            expr,
            [
                slot(pi, 9),
                R * up - n * bp,
                slot(pi, 10),
                M * up - n * ap,
                slot(rr, 11),
                slot(pi, 7),
                2 * R * ap - n * ps,
                ps,
                ap,
                bp,
                up,
                n,
            ],
        )
    )


def check_rows(Q):
    p = [v.subs({f: 0, W: 0}) for v in Q]
    assert p[0] == p[1] == 0
    X = 2 * (g - alpha) - 2 * j**2 - 1
    Y = 4 * j**3 + (2 * alpha + 3) * j + eta
    assert s.expand(Q[0] - X * W + Y * f) == 0
    assert (
        s.expand(
            Q[2].xreplace(dict.fromkeys(layer2, 0))
            - X * V
            + Y * d
            - W**2
            + (alpha + 6 * j**2 + s.Rational(3, 2)) * f**2
        )
        == 0
    )
    j1 = s.Matrix(Q[:2]).jacobian([f, W]).subs({f: 0, W: 0})
    j2 = s.Matrix(p[2:4]).jacobian([d, V])
    assert j1 == j2
    det = j1.det().expand()
    assert s.expand(det.diff(z0) + Y) == 0 and not det.has(*layer2, d, V)
    assert all(s.Poly(q, d, V).total_degree() <= 1 for q in p[2:4])
    ps = (g - alpha - j**2 - s.Rational(1, 2)) ** 2 - (
        j**4
        + (alpha + s.Rational(3, 2)) * j**2
        + eta * j
        + rho
        + alpha / 4
        + s.Rational(1, 8)
    )
    assert s.expand(Q[7] - ps) == 0
    n = -(b0 + h + 3 * j) / 2
    assert p[11] == n and s.expand(p[6] + n * ps) == 0
    assert (
        s.expand(p[4] - x0 + j * (b0 + h) + c0 + 3 * j**2 / 2 + s.Rational(3, 8)) == 0
    )
    assert (
        s.expand(
            p[5]
            - y0
            + (g - alpha) * (b0 + h + 3 * j)
            + alpha * h
            + b0 * (j**2 - s.Rational(1, 4))
            + 2 * c0 * j
        )
        == 0
    )
    print(
        "Pure rows, two equal horizontal matrices, arbitrary second layer and slope verified"
    )
    assert not any(v.subs(dict.fromkeys(layer2 + [V, d], 0)) for v in p[2:4])
    return det


def contact(Q):
    H, k, r = s.symbols("H k r")
    v = (k - r**2) / H
    beta = -(H**2) - 4 * H * j * r - H * (k + r**2) - k / 2 + s.Rational(1, 4)

    def deriv(p):
        return p.diff(j) + 2 * r * p.diff(H) + 12 * j * p.diff(k) + 2 * v * p.diff(r)

    def scaled(p):
        return s.cancel(
            p.subs({w: 0 for w in layer2})
            .subs(
                {
                    W: r * f,
                    V: r * d + v * f * f,
                    g: alpha + j * j + (1 + H) / 2,
                    eta: H * r - 2 * alpha * j - 4 * j**3 - 3 * j,
                }
            )
            .subs(alpha, k - 6 * j**2 - s.Rational(3, 2))
        )

    assert scaled(Q[0]) == scaled(Q[2]) == 0
    assert s.expand(scaled(Q[9]) - f * beta) == 0
    assert s.cancel(scaled(Q[8]) - d * beta - f**2 * deriv(beta) / 2) == 0
    assert (
        s.cancel(scaled(W * Q[8] - V * Q[9]) - f**3 * r**2 * deriv(beta / r) / 2) == 0
    )
    assert s.cancel(deriv(scaled(Q[7]))) == 0
    R0, S0 = (
        r * scaled(Q[10]) - scaled(Q[11]) * beta,
        v * scaled(Q[10]) - scaled(Q[11]) * deriv(beta) / 2,
    )
    assert s.cancel(scaled(Q[1]) - f * R0) == 0
    assert s.cancel(scaled(Q[3]) - d * R0 - f**2 * S0) == 0
    assert s.cancel(r * S0 - v * R0 + scaled(Q[11]) * r**2 * deriv(beta / r) / 2) == 0
    assert all(
        set(s.Poly(scaled(Q[i]), f, d).monoms()) <= {(0, 0), (1, 1), (3, 0)}
        for i in [4, 5, 10, 11]
    )
    print("Fixed P derivative and compact variables verified")


a, q, b, c, w, x, y, z, A, B, D, G, t = s.symbols("a q b c w x y z A B D G t")
T = w + q * (b + 3 * a)
F = w * a + q * (b * a + c + 3 * a * a / 2) + 3 * q * q / 8 - x
L = a**4 + A * a * a + B * a + D + q * (3 * a * a / 2 + A / 4) + q * q / 8
Z = y - A * w - q * (b * (a * a - q / 4) + 2 * c * a) - T * (a * a + q / 2)
Rf = s.cancel(
    (y - A * w - x**2 / w) ** 2
    - w**2 * ((x / w) ** 4 + A * (x / w) ** 2 + B * x / w + D)
)
R = s.expand(Z * Z - T * T * L)
delta = w * w + (2 * b * w + 6 * x) * q + (b * b - 6 * c) * q**2 - 9 * q**3 / 4


def scales(Q):
    subst = {
        j: a * t,
        g: (G + A) * t**2,
        alpha: A * t * t,
        eta: B * t**3,
        rho: D * t**4,
        b0: b * t,
        c0: c * t**2,
        h: w * t**3,
        x0: x * t**4,
        y0: y * t**5,
        z0: z * t**6,
        f: 0,
        W: 0,
    }
    for i, degree, target in [
        (4, 4, -F),
        (5, 5, Z - T * (G - a * a - q / 2)),
        (7, 4, (G - a * a - q / 2) ** 2 - L),
        (11, 3, -T / 2),
    ]:
        assert (
            s.expand(Q[i].xreplace(subst) - t**degree * target.subs(q, 1 / t**2)) == 0
        )
    assert s.expand(T**2 - 6 * q * F - delta) == 0
    assert s.degree(R, a) == 5
    print("Three physical scale equations verified")


def norm():
    # Pseudo-divide R by F. Four eliminations leave u a + v.
    params = [q, b, c, w, x, y, A, B, D]
    ctx = fmpq_mpoly_ctx.get(tuple(map(str, params)))

    def mp(h):
        return ctx.from_dict({k: fmpq(str(v)) for k, v in s.Poly(h, *params).terms()})

    def back(p):
        return s.Add(
            *(
                s.Rational(str(co))
                * s.prod(z ** int(e) for z, e in zip(params, idx, strict=True))
                for idx, co in p.terms()
            )
        )

    f2, f1, f0 = map(mp, s.Poly(F, a).all_coeffs())
    r = list(map(mp, s.Poly(R, a).all_coeffs()))
    for _ in range(4):
        u, *r = r
        r = [v * f2 for v in r]
        r[0] -= u * f1
        r[1] -= u * f0
    u, v = r
    N, rem = divmod(f2 * v * v - f1 * u * v + f0 * u * u, f2**4 * mp(q**2))
    assert not rem and N.degrees()[0] == 13
    assert mp(-3 * b * w**5 * Rf) == ctx.from_dict(
        {k: v for k, v in N.terms() if k[0] == 0}
    )
    assert mp(s.Rational(19683, 8192) * q**13) == ctx.from_dict(
        {k: v for k, v in N.terms() if k[0] == 13}
    )
    print("Degree 13 norm verified with", len(N), "monomials")
    return tuple(map(back, (N, u, v)))


def psign(x):
    return int(x > 0) - int(x < 0)


def index(Q, P):
    # Cauchy index of P/Q on the positive half-line.
    p = P % Q
    seq = []
    while Q:
        seq.append(
            (psign(next(v for v in Q.coeffs() if v)), psign(Q.leading_coefficient()))
        )
        if not p:
            break
        Q, p = p, -(Q % p)
        if p:
            p = p / abs(p.leading_coefficient())
    return sum(int(a0 != b0) - int(a1 != b1) for (a0, a1), (b0, b1) in pairwise(seq))


def sample(Dat, J, ctr, vec, count):
    aa, bb, _dd = ctr
    b1, c1, w1, _x1, y1, z1 = vec
    data = dict(zip((A, B, D, b, c, w, x, y, z), ctr + vec, strict=True))

    def ev(p):
        return Poly(
            [fmpq(str(v)) for v in reversed(s.Poly(p.xreplace(data), q).all_coeffs())]
        )

    N, U, V0 = map(ev, Dat)
    assert N == ev(s.cancel(s.resultant(F.xreplace(data), R.xreplace(data), a) / q**2))
    assert N.gcd(N.derivative()).degree() == 0

    def inv(p):
        g0, w0, _ = p.xgcd(N)
        assert g0 == 1
        return w0

    q0 = Poly([0, 1])
    iQ = inv(q0)
    A0 = (-V0 * inv(U)) % N
    T0 = w1 + q0 * (b1 + 3 * A0) % N
    G0 = ((y1 - aa * w1 - q0 * (b1 * (A0**2 - q0 / 4) + 2 * c1 * A0)) * inv(T0)) % N
    assert N.gcd(4 * A0**3 + (3 * q0 + 2 * aa) * A0 + bb).degree() == 0
    # J/t as an element of QQ[q]/N. Prove invertibility at every root.
    coords = [j, g, b0, c0, h, z0, alpha, eta]
    vals = [A0, G0 + aa, b1, c1, w1, z1, aa, bb]
    weights = [1, 2, 1, 2, 3, 6, 2, 3]
    u0 = Poly()
    for powers, co in s.Poly(J, *coords).terms():
        k = sum(i * h for i, h in zip(powers, weights, strict=True))
        assert k % 2
        z1 = Poly([fmpq(str(co))]) * iQ ** (k // 2) % N
        for val, power in zip(vals, powers, strict=True):
            z1 = (z1 * val**power) % N
        u0 += z1
    assert N.gcd(u0).degree() == 0
    nr = index(N, N.derivative())
    deg = -index(N, U)
    weighted = -index(N, U * T0)
    sf = int(s.sign(Rf.xreplace(data)))
    su = -psign(b1 * w1)
    assert (
        nr == count
        and deg == psign(w1) * (su - sf) // 2
        and weighted == (2 - su - sf) // 2
    )
    print(ctr, vec, "roots, degree, weighted degree", nr, deg, weighted)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    Q = rows()
    J = check_rows(Q)
    contact(Q)
    scales(Q)
    dt = norm()
    for ctr, k in [([3, -2, 1], 4), ([2, 1, -3], 2)]:
        for vec, cnt in [
            ([2, 1, 1, 3, 2, 5], k),
            ([-2, 1, 1, 3, 2, 5], k - 1),
            ([-2, 1, 1, 3, 30, 5], 0),
            ([-2, 1, -1, 3, 30, 5], 1),
            ([1, 2, -1, 1, 100, 5], 2),
        ]:
            sample(dt, J, ctr, vec, cnt)
    print("PASS")
