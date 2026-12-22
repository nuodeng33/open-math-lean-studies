"""Independent compact-section calculation for the tilted six-product square.

Run next to square_zero32.py with SymPy, python-flint and assertions enabled.
"""

import sympy as s

import square_zero32 as raw

C, M, H, r, v = s.symbols("C M H r v")
j, f, d = raw.j, raw.f, raw.d
Y, P, lam, r0, e = s.symbols("Y P l r0 e")
LABELS = (raw.b0, raw.c0, raw.h, raw.x0, raw.y0, raw.z0)


def rows():
    q = raw.rows()
    aa = H * v + r**2 - 6 * j**2 - s.Rational(3, 2)
    bb = H * r - 4 * j**3 - (2 * aa + 3) * j
    ss = {
        raw.alpha: aa,
        raw.eta: bb,
        raw.W: r * f,
        raw.V: r * d + v * f**2,
        raw.g: H / 2 + aa + j * j + s.Rational(1, 2),
        **dict.fromkeys(raw.layer2, 0),
    }

    def sub(k):
        return s.expand(q[k].xreplace(ss))

    def row(k):
        p = s.Poly(sub(k), f, d)
        assert set(p.monoms()) <= {(0, 0), (1, 1), (3, 0)}
        return p.nth(0, 0) + M * p.nth(1, 1) + C * p.nth(3, 0)

    assert sub(0) == sub(2) == 0
    beta = s.cancel(sub(9) / f)
    theta = s.cancel((sub(8) - d * beta) / f**2)
    assert not (beta.has(f, d) or theta.has(f, d))
    T = s.expand(r * theta - v * beta)
    F, G, U, n, L = map(row, (4, 5, 10, 11, 6))
    R = U - theta * n / v
    assert not any(Q.has(raw.rho) for Q in (F, G, U, n))
    assert s.expand(sub(1) - f * (r * U - n * beta).xreplace({C: f**3, M: f * d})) == 0
    assert s.cancel(r * U - n * beta - r * R - n * T / v) == 0
    assert F.diff(M) == -2 * H * v
    for row0 in (F, G, R, n, L):
        assert s.Poly(row0, C, M, *LABELS).total_degree() == 1
    return T, F, G, R, n, L


def eliminate(F, G):
    return s.cancel(G - G.diff(M) * F / F.diff(M))


def scale(p, w):
    a = s.cancel(lam**w * p.xreplace({H: -Y / lam**2, j: P / lam, r: r0 / lam}))
    num, den = a.as_numer_denom()
    assert den.free_symbols <= {Y, v}
    assert den.subs({Y: 1, v: -1}) != 0
    assert all(i % 2 == 0 for (i,) in s.Poly(num, lam).monoms())
    return s.expand(a)


def check_columns(G, R):
    for row, w in ((G, 5), (R, 6)):
        zero = row.subs({C: 0, **dict.fromkeys(LABELS, 0)})
        parts = [zero] + [row.diff(a) for a in LABELS]
        for i, col in enumerate(parts):
            if not col:
                continue
            a = scale(col, w - i)
            if i <= 2:
                assert a.subs(lam, 0) == 0
    assert G.diff(raw.y0) == R.diff(raw.z0) == 1
    assert G.diff(raw.z0) == R.diff(raw.y0) == 0
    print("Label weights verified. Columns 1, b, c gain two powers.")


def at(E, p):
    return s.factor(p.xreplace(E))


def check():
    T, F, G, R, n, L = rows()
    G = eliminate(F, G)
    R = eliminate(F, R)
    L = eliminate(F, L)
    n = eliminate(F, n)
    assert not L.has(raw.y0, raw.z0)
    check_columns(G, R)
    tab = [
        scale(T, 4),
        scale(G.diff(C), 2),
        scale(R.diff(C), 3),
        scale(L.diff(C).subs(raw.rho, 0), 4),
        scale(n.diff(C), 0),
    ]
    point = {Y: 1, r0: -2 * P, v: -1, lam: 0, e: 0}
    vars0 = [Y, r0, v]
    S = s.Matrix(
        [
            tab[0],
            Y * r0 + 2 * P + 3 * P * lam**2 + e,
            Y * v + 1 + 4 * P**2 + s.Rational(3, 2) * lam**2 - r0**2,
        ]
    )
    assert all(at(point, entry) == 0 for entry in S)
    J = S.jacobian(vars0).xreplace(point)
    assert s.factor(J.det()) == -1
    dx = -(J.inv() * S.jacobian([e, lam]).xreplace(point) * s.Matrix([e, lam]))

    def jet2(a):
        delta = [*dx, e, lam]
        x = [*vars0, e, lam]
        return sum(
            delta[i] * delta[j] * at(point, a.diff(x[i], x[j])) / 2
            for i in range(5)
            for j in range(5)
        )

    d2 = -(J.inv() * s.Matrix([jet2(a) for a in S]))

    def jet(pp):
        ans = (
            at(point, pp)
            + jet2(pp)
            + sum(at(point, pp.diff(y)) * (dx[i] + d2[i]) for i, y in enumerate(vars0))
            + sum(at(point, pp.diff(y)) * y for y in [e, lam])
        )
        return s.expand(ans)

    xi = 2 * (8 * P**2 - 3) * (1 - 20 * P**2 + 32 * P**4)
    zeta = -512 * P**7 + 800 * P**5 - 336 * P**3 + 36 * P
    gc, bc = map(jet, tab[1:3])
    assert s.expand(gc + lam**2 - xi * e**2) == 0
    assert s.expand(bc - e - 2 * P * lam**2 - zeta * e**2) == 0
    print("Shape Jacobian -1. Both second-order expansions verified for symbolic P.")
    print("xi(P) =", s.factor(xi), "zeta(P) =", s.factor(zeta))
    # At alpha = eta = 0 and j=p>0, P=1/sqrt(2) and lambda=1/(sqrt(2)*p).
    ep = {P: s.sqrt(2) / 2, e: 0}
    jets = [s.expand(jet(a).subs(ep)) for a in tab[1:]]
    assert jets == [
        -(lam**2),
        s.sqrt(2) * lam**2,
        s.Rational(9, 2) * lam**2,
        2 + 30 * lam**2,
    ]
    print("At the endpoint, gc, bc/p, lc/p^2, nc tend to -1, 2, 9, 2.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()
