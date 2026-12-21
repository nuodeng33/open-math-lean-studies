"""Boundary parameters 3 and -5 in the even first-order system."""

import sympy as sp
from b_p_parameter import (
    S0,
    C,
    Frest,
    G,
    J,
    L,
    P,
    Q,
    a,
    d,
    e,
    head,
    m,
    phi,
    prime,
    q7,
    r0,
    r1,
    r2,
    s,
    t,
    u,
    v,
    variables,
    w,
)


def three():
    # Units: raw degrees twice the second normal size, w recorded separately.
    weights = [2, 3, 0, 5, 6, 2, 4, 2, 0]
    for g0, degrees in zip(
        (G, P, Q, J), ([9, 5], [10, 6, 2], [11, 7, 3], [15, 11, 7, 3])
    ):
        assert g0.expand().as_poly(w).degree() == len(degrees) - 1
        for j0, cap in enumerate(degrees):
            assert head(g0.coeff(w, j0), weights)[0] == cap
    assert C.diff(d) == -3 * v and C.diff(v) == -3 * d and C.diff(u) == S0
    assert P.coeff(w, 2) == -3 * d and Q.coeff(w, 2) == -3 * v
    assert G.coeff(w, 1).diff(d) == -6 * v
    assert J.coeff(w, 3) == 20 * a + 8 * d + 20 * m / 3 + 40 * u + 8 * v - sp.Rational(
        100, 3
    )
    # Large second normal scale. Terms of log-size 3 in P_w + J_w/S
    # with v*S ~ -w^2. Keep d*w as a separate variable.
    dw = sp.Symbol("D")
    js = J.coeff(w, 3)
    cp = P.coeff(w, 1)
    assert sp.expand(cp.subs(m, 3)).coeff(v, 2) == 24
    assert head(cp.subs({m: 3, d: 0}), weights)[1] == -40 * u**3 + 24 * v**2
    assert head(cp.diff(v).subs(m, 3), weights)[1] == 48 * v
    assert js.diff(v) == 8
    y = sp.solve(-3 * dw - 48 * v**2 + 8 * v**2, dw)[0]
    assert sp.expand(-6 * y - 40 * u**3 + 24 * v**2 - 24 * v**2) == 40 * (
        2 * v**2 - u**3
    )
    assert head(r1.subs({m: 3, a: 0, d: 0}), weights)[1] == 40 * u**3 - 24 * v**2
    assert (80 - 24) % prime != 0
    # Bounded second normal scale.
    ch = {m: 3, d: 0, v: 0, a: sp.Rational(2, 3) - 2 * u}
    assert sp.expand(S0.subs(ch)) == 0
    q = sp.expand(q7.subs(ch))
    pw = sp.expand((P.diff(w) - 3 * G.diff(w) / 2).subs(ch))
    assert q == sp.expand(8 * (45 * u**2 - 30 * u + 47) / 9)
    assert pw == sp.expand(-20 * (6 * u**3 - 27 * u**2 - 12 * u - 1) / 3)
    assert sp.gcd(q * 9, (pw * 3 * (3 * u - 1)).expand(), modulus=prime) == 1
    print("m=3: both scales and last gcd PASS", flush=True)


def minus_five():
    b, h = sp.symbols("b h")

    def tweak(p):
        return sp.expand(p.subs(m, b - 5))

    def edge(p, j, loose=False):
        weights = [[1, 2, 2, 3, 4, 0, 2, 1, 0, -1], [2, 3, 4, 5, 6, 1, 4, 2, 0, 0]][j]
        if loose:
            weights[-1] = 0
        return head(tweak(p), weights, variables + [b])

    for j0, (Z, R) in enumerate([(1, 2), (2, 3)]):
        assert edge(r1.subs(w, 0) + 3 * (m + 5) * v**2, j0, True)[0] <= 3 * Z
        assert edge(r2.subs(w, 0), j0, True)[0] <= R + 2 * Z
        for poly, cap in (
            (Frest.diff(d), 2 * R + 4 * Z),
            (Frest.diff(w), R + 4 * Z),
            (G.diff(d), R + 2 * Z),
            (Frest.diff(s), 2 * R + 2 * Z),
            (Frest.diff(e), 3 * R + Z),
            (L[2], R + Z),
        ):
            assert edge(poly, j0)[0] <= cap
    assert G.diff(d, w) == -6 * v
    assert Frest.diff(d).expand().coeff(w, 3) == 8
    assert Frest.diff(w).expand().coeff(w, 2).coeff(v, 1) == 24

    # At the first endpoint Z^2=R, the other parameter h' is -5.
    # The intersection with the second face gives exactly h'=0.
    ell = -8
    F = (
        -5 * u * v**3 * e
        + s * (15 * u**2 * v**2 / 2 + h * v**3)
        - s**3 / 3
        + t * (5 * u**3 * v + 3 * h * u * v**2 + b * v**3 + 2 * s * e)
        + 55 * u**3 * v**3 / 3
        + 11 * h * u * v**4 / 2
        + 11 * b * v**5 / 10
        + a * h * (5 * v**4 / 8 - t**2 / 2)
    )
    X0 = 15 * u**2 + 15 * u * a + 3 * h + 5 * a**2 - s * a
    X1 = (
        5 * u**3
        + 15 * u**2 * a / 2
        + 6 * u * h
        + 5 * u * a**2
        + 3 * b
        + 3 * h * a
        + e * a
        + a**3
    )
    for poly, deg, expected in (
        (phi, (9, 15), ell * F),
        (r0.subs(w, 0), (4, 7), -ell * X0),
        (r1.subs(w, 0), (3, 6), -ell * X1),
        (L[0], (3, 5), -ell * (15 * u + 5 * a - s)),
    ):
        d0, f0 = edge(poly, 0)
        d1, _f1 = edge(poly, 1)
        assert (d0, d1) == deg
        for hv, expr in [
            (-5, f0),
            (0, head(f0, [2, 3, 4, 5, 6, 1, 4, 2, 0, 0], variables + [b])[1]),
        ]:
            if hv == 0:
                assert (
                    head(f0, [2, 3, 4, 5, 6, 1, 4, 2, 0, 0], variables + [b])[0] == d1
                )
            comp = expr.subs({b: ell * b, e: ell * e})
            left = comp if poly == phi else comp.subs(v, 1)
            assert sp.expand(left - expected.subs(h, hv)) == 0
    rows = [F.diff(k0).subs(v, 1) for k0 in (u, v, s, e, t)] + [X0, X1]
    for axis in (a, u, s, e, h):
        ch = {axis: 1} if axis == a else {axis: 1, a: 0}
        vs = [k0 for k0 in (e, b, u, h, s, t) if k0 not in ch]
        eqs = [g0.subs(ch).expand() for g0 in rows]
        assert list(
            sp.groebner(
                [sp.Poly(q, *vs).clear_denoms(convert=True)[1].as_expr() for q in eqs],
                *vs,
                modulus=prime,
                order="grevlex",
            )
        ) == [1]
    # t/v^2 tending to infinity.
    ch = {s: 0, e: 0, a: 0, h: -5 * u**2, b: sp.Rational(25, 3) * u**3, v: 1}
    assert sp.expand(F.coeff(t, 1).subs(ch)) == -5 * u**3 / 3
    assert sp.expand(F.subs(t, 0).diff(u).subs(ch)) == 55 * u**2 / 2
    assert sp.Rational(55, 2) - 5 == sp.Rational(45, 2)
    print("m=-5: supports, quotient faces and five modular charts PASS")


if __name__ == "__main__":
    three()
    minus_five()
