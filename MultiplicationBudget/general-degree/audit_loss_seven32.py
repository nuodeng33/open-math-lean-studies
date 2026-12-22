"""Norm, signed index and lost-pivot checks for the degree-25 direction."""

from itertools import pairwise

import sympy as sp
from flint import fmpq
from flint import fmpq_poly as Poly

from audit_vertical32 import a, c, get_chart, l

m, n, r, d, t, z = sp.symbols("m n r d t z")
h, k = c[9], c[10]


def rows(chart):
    F, G, J = chart
    A, B, C = (
        sum(
            x * f.diff(c[i])
            for i, x in zip((7, 8, 10, 11, 12, 13), (1, t, m, n, r, d), strict=True)
        )
        for f in chart
    )
    cr = (A, B, C)
    P = sp.expand(A * G - B * F)
    T = sp.expand(A * J - C * F)
    return F, G, J, *cr, P, T


def poly(expr, x):
    return Poly(
        [fmpq(str(v)) for v in reversed(sp.Poly(expr, x, domain=sp.QQ).all_coeffs())]
    )


def coeffs(expr):
    return [poly(p, l) for p in reversed(sp.Poly(expr, a).all_coeffs())]


def norm(f, g):
    # det(multiplication by f mod the monic associate of g), without resultants.
    cfs = coeffs(g)
    assert cfs[-1].degree() == 0
    rel = [-v / cfs[-1][0] for v in cfs[:-1]]
    q = len(rel)
    vec = coeffs(f)

    def red(u):
        return [v + w * u[q] for v, w in zip(u[:q], rel, strict=True)]

    vec += [Poly()] * (q - len(vec))
    while len(vec) > q:
        vec = vec[: -q - 1] + red(vec[-q - 1 :])
    matrix = []
    for _ in range(q):
        matrix.append(vec)
        vec = red([Poly(), *vec])
    # Rows are the images of basis vectors. Fraction-free elimination.
    prev = Poly([1])
    sign = 1
    for i in range(q - 1):
        if not matrix[i][i]:
            j = next(j for j in range(i + 1, q) if matrix[j][i])
            matrix[i], matrix[j] = matrix[j], matrix[i]
            sign *= -1
        pivot = matrix[i][i]
        for j in range(i + 1, q):
            for u in range(i + 1, q):
                v = matrix[j][u] * pivot - matrix[j][i] * matrix[i][u]
                matrix[j][u], rem = divmod(v, prev)
                assert not rem
        prev = pivot
    return sign * matrix[-1][-1]


def sg(z):
    return int(z > 0) - int(z < 0)


def index(q, p):
    p = p % q
    signs = []
    while q:
        v = sg(q.leading_coefficient())
        signs.append((v * (-1) ** q.degree(), v))
        if not p:
            break
        q, p = p, -(q % p)
        if p:
            p = p / abs(p.leading_coefficient())
    return sum(int(x[0] != y[0]) - int(x[1] != y[1]) for x, y in pairwise(signs))


def sample(polys, context, direction):
    base = {
        **dict(zip(c[2:], context, strict=True)),
        **dict(zip((m, n, r, d, t), direction, strict=True)),
    }
    return [q.xreplace(base).expand() for q in polys]


def at(out, L):
    _F, _G, _J, A, _B, _C, P, T = [poly(u.subs(l, L), a) for u in out]
    assert P.gcd(P.derivative() * A * T).degree() == 0
    return -index(P, A * T), index(P, T) + index(P, Poly([1]))


def extra(out, time):
    F, G, J, _A, B, C, _P, _T = out
    den = F.subs(l, time)
    H = B * J - C * G
    chi = H.subs(l, time)
    axis = F.subs(a, 0)
    root = -axis.coeff(l, 0) / axis.coeff(l)
    if root != time:
        w = H.subs({a: 0, l: root}) - H.subs({a: 0, l: time})
        chi += w * den / den.subs(a, 0)
    u, v = poly(a * den, a), poly(chi, a)
    assert u.gcd(v).degree() == 0
    return index(u, v)


def asymptotic(q):
    F, G, J, A, B, C, P, T = q

    def top(f, w, eta=1):
        b = sp.Poly(f, a, l)
        u = max(w * i + 2 * j for i, j in b.monoms())
        return u, sp.expand(
            sum(cf * z**i * eta**j for (i, j), cf in b.terms() if w * i + 2 * j == u)
        )

    def check(p, e, wt, ans, eta):
        k, w = top(p, e, eta)
        assert k == wt and sp.expand(w - ans) == 0, (k, w, ans)

    # Test the angular signs by a signed remainder sequence.
    assert sp.expand(P.coeff(a, 7) - 224 * (l + 2 * t)) == 0 and T.coeff(a, 8) == -1568
    outer = poly(top(P, 4)[1], z)
    other = poly(top(T, 4)[1], z)
    Z = Poly([0, 1])
    roots = outer // (Z**3)
    assert roots.degree() == 4 and index(roots, roots.derivative()) == 4
    assert roots.gcd(other).degree() == 0
    assert index(roots, other * Z) == 2
    assert index(roots, other) == -4
    # The leading terms of the two reduced minors on the axes.
    R = G - 3 * (l**2 + 2 * a) * F
    assert (R.diff(a) + 6 * F).subs(l, 0).expand() == 0
    reduced = {m: 0, n: 0, r: 0, d: 0}
    Q = sp.cancel(P.subs(reduced) / (4 * a))
    V = sp.cancel(T.subs(reduced) / (4 * a))
    assert (Q.subs(t, 0) + l * R).expand() == 0
    assert (Q - (t - l) * R).subs(a, 0).expand() == 0
    assert (V - (t - l) * (J + l * (c[2] - 4 * l**2) * F)).subs(a, 0).expand() == 0
    assert (V + a * (7 * a + c[2] / 2) * F).subs({t: 0, l: 0}).expand() == 0
    bb = {m: 0}
    jac = A.diff(a) * B.diff(l) - A.diff(l) * B.diff(a)
    assert sp.expand(jac.subs(l, t) + 96 * t * a**2) == 0
    assert sp.expand(P.subs({m: 0, t: 0, l: 0}) - 2 * r * F.subs(l, 0)) == 0
    assert (
        sp.expand(
            P.subs(bb).coeff(a, 6).subs(l, -2 * t) - 48 * t * (1232 * t**2 - c[2])
        )
        == 0
    )
    for eta in (-1, 1):
        check(P, 1, 21, -24 * z * (14 * eta * z * z + m), eta)
        check(T, 1, 23, 32 * z * (7 * z * z - eta * m), eta)
        check(P, -14, 6, 4 * eta * h * m - 24 * m * z, eta)
        check(T, -14, 8, 12 * h * m - 32 * eta * m * z, eta)
        check(P.subs(bb), -1, 15, 8 * z * (r - 42 * eta * z * z), eta)
        check(T.subs(bb), -1, 19, -32 * n * z, eta)
        check(T.subs({m: 0, n: 0}), -1, 17, 224 * z**3, eta)
        check(P.subs(bb), -14, 2, 4 * r * (2 * z - eta * h), eta)
        check(G, -14, 6, 12 * z - 2 * eta * h, eta)
        check(J, -14, 8, 16 * eta * z - 6 * h, eta)
        check(A.subs(bb), -14, -12, -4 * eta * z, eta)
        check(B, -14, 0, -2 * r, eta)
        check(C, -14, 4, 8 * n, eta)
        check(P.subs({m: 0, r: 0}), -5, 3, -16 * z * (21 * eta * z * z + h), eta)
        check(T.subs({m: 0, r: 0}), -5, 15, -32 * n * z, eta)
        check(T.subs({m: 0, n: 0, r: 0}), -5, 11, 8 * d * z, eta)
        check(
            T.subs({m: 0, n: 0, r: 0, d: 0}), -5, 5, 8 * z * (28 * z**2 - eta * h), eta
        )
    print(
        "Angular real roots and indices, inner powers of both signs, finite and reciprocal conditions verified"
    )


def trials(polys):
    # c2 through c13 at the base of each line.
    base = [3, -2, 7, 11, -5, 2, 13, 2, -3, 5, -7, 17]
    epsilon = sp.Rational(1, 2**64)
    bound = 2**64
    cases = [
        (2, 3, 5, -7, 1),
        (0, 0, 5, -7, 0),
        (0, -2, 5, -7, 0),
        (0, -2, 5, -7, 1),
        (0, 2, -12, -7, 2),
        (0, 2, -12, 48, 2),
        (0, 2, -12, 73, 2),
    ]
    for i, dr in enumerate(cases + [cases[4]] * 3):
        ctx = base.copy()
        M, N, R, D, time = dr
        if i == 7:  # reciprocal root of multiplicity two
            ctx[0] = 1232 * time**2
        if i == 8:  # genuine turning at l=t, a=1
            u = sample(polys, ctx, dr)[0].subs({a: 1, l: time})
            ctx[8] += u / 2
        if i == 9:  # A=F has a coinciding axis point
            ctx[8] = -time * ctx[7]
        out = sample(polys, ctx, dr)
        F, G, J, A, B, C, P, T = out
        if M:
            idx = {a: M / (2 * (time - l))}
            u, v = [poly(w.subs(idx).cancel().as_numer_denom()[0], l) for w in (B, C)]
            assert u.gcd(v).degree() == 0
        if i == 7:
            assert sp.degree(P.subs(l, -2 * time), a) == 5
        if i == 9:
            assert not F.subs({a: 0, l: time})
        if i == 8:
            here = {a: 1, l: time}
            assert (
                P.diff(a).subs(here) == 0
                and P.diff(a, 2).subs(here) != 0
                and P.diff(l).subs(here) != 0
            )
        K = norm(P, T)
        E = norm(A, F)
        extra_poly, rem = divmod(K, E)
        assert not rem and (K.degree(), E.degree()) == (
            (99, 12) if M else (90, 6) if N else (87, 6)
        )
        left, right = at(out, -bound), at(out, bound)
        total = 3 if M or not N else 3 - sg(N)
        assert right[1] - left[1] == 2 * total
        Eidx = extra(out, time) if not M else None
        if not M and N:
            assert right[0] - left[0] == 2 * sg(N) * (sg(R) - sg(ctx[7]))
            assert at(out, -2 * time - epsilon)[0] == at(out, -2 * time + epsilon)[0]
            jump = 0
            if time * R < 0:
                assert R == -6 * time
                assert all(C.subs({a: j, l: time}) != 0 for j in (-1, 1))
                jump = -sg(time) * sum(
                    sg(int(C.subs({a: j, l: time}))) for j in (-1, 1)
                )
            assert at(out, time + epsilon)[0] - at(out, time - epsilon)[0] == 2 * jump
        if i in (2, 3, 4, 7, 8, 9):
            assert Eidx != total
        print(
            i,
            dr,
            K.degree(),
            E.degree(),
            index(extra_poly, extra_poly.derivative()),
            "slice",
            left,
            right,
            "index",
            Eidx,
        )
    F, G, J, A, B, C, P, T = sample(polys, base, (0, 2, -12, 56, 2))
    U, V = sp.Matrix([F, G, J]), sp.Matrix([A, B, C])
    here = {a: 1, l: 2}
    assert V.subs(here) == sp.zeros(3, 1) and C.subs({a: -1, l: 2}) == -32
    assert sp.Matrix.hstack(U, V.diff(a), V.diff(l)).subs(here).det() == -55279840
    assert norm(P, T).degree() == 90 and norm(A, F).degree() == 6
    print("One transverse simultaneous zero, determinant -55279840")
    for N, D, time in [
        (2, -7, 0),
        (0, 7, 0),
        (0, 0, 0),
        (2, -7, 2),
        (0, 7, 2),
        (0, 0, 2),
    ]:
        out = sample(polys, base, (0, N, 0, D, time))
        F, G, J, A, B, C, P, T = out
        Q = sp.cancel(P / (4 * a if time else -4 * a * l))
        V = T if N or D else sp.cancel(T / (4 * a))
        L = norm(Q, V)
        expected = (
            (87 if N else 83 if D else 73) if time else (79 if N else 75 if D else 66)
        )
        assert L.degree() == expected

        def signed(x, Q=Q, V=V):
            U, W = poly(Q.subs(l, x), a), poly(V.subs(l, x), a)
            assert U.gcd(W).degree() == 0
            return index(U, W)

        if N or D:
            assert poly(Q.subs(a, 0), l).gcd(poly(C.subs(a, 0), l)).degree() == 0
            if time:
                assert F.subs({a: 0, l: time}) != 0
                assert signed(bound) - signed(-bound) == 2 * (
                    -4 + (sg(N) if N else -sg(D))
                )
                iv = index(
                    poly(F.subs(l, time), a), poly((B * J - C * G).subs(l, time), a)
                )
                assert iv == 3
            else:
                assert poly(Q.subs(l, 0), a).gcd(poly(C.subs(l, 0), a)).degree() == 0
        else:
            W = poly((G - 3 * l**2 * F).subs(a, 0), l)
            U = poly((J + l * (base[0] - 4 * l**2) * F).subs(a, 0), l)
            assert W.gcd(U).degree() == 0
            if time:
                assert F.subs({a: 0, l: time}) != 0
                assert (
                    sp.Matrix([Q, V]).jacobian([a, l]).subs({a: 0, l: time}).det() != 0
                )
            else:
                q0 = poly(Q.subs(l, 0), a)
                assert q0.gcd(q0.derivative()).degree() == 0
                assert q0(0) and q0(fmpq(-base[0], 14))
                assert signed(0) == 2 and signed(bound) == -2
        print(
            "m=r=0",
            N,
            D,
            time,
            "degree",
            L.degree(),
            "index endpoints",
            signed(-bound),
            signed(bound),
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    P0 = rows(get_chart())
    asymptotic(P0)
    trials(P0)
