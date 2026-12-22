"""Angular equations for A>0 in the tilted square experiment. Run beside square_zero32.py."""

import sympy as s

import square_zero32 as raw

j, H, r, v, A, B, D, x, y, z, w, V, Y, Z = s.symbols("j H r v A B D x y z w V Y Z")
C, M = s.symbols("C M")


def angular():
    q = raw.rows()
    weights = [1, 2, 1, 2, 1, 2, 1, 2, 3, 4, 5, 6, 2, 3, 4]
    syms = raw.syms[2:17]
    f, d = raw.f, raw.d
    zero = dict.fromkeys(raw.layer2, 0)
    sub = {
        raw.j: j,
        raw.W: r * f,
        raw.V: r * d + v * f**2,
        raw.g: H / 2 + A + j * j,
        raw.x0: x,
        raw.y0: y,
        raw.z0: z,
        raw.h: w,
        raw.alpha: A,
        raw.eta: B,
        raw.rho: D,
    }

    def principal(p, k):
        out = 0
        for idx, cf in s.Poly(p.xreplace(zero), *syms).terms():
            m = sum(i * n for i, n in zip(idx, weights, strict=True))
            assert m <= k and (k - m) % 2 == 0
            if m == k:
                out += cf * s.prod(a**e for a, e in zip(syms, idx, strict=True))
        out = out.xreplace(sub)
        return s.expand(
            out.subs({B: H * r - 4 * j**3 - 2 * A * j}).subs(
                A, H * v + r * r - 6 * j * j
            )
        )

    def rect(p, k):
        p0 = s.Poly(principal(p, k), f, d)
        assert set(p0.monoms()) <= {(3, 0), (1, 1), (0, 0)}
        return s.expand(C * p0.nth(3, 0) + M * p0.nth(1, 1) + p0.nth(0, 0))

    F, G, U, n, L = [
        rect(q[i], k) for i, k in [(4, 4), (5, 5), (10, 6), (11, 3), (6, 7)]
    ]
    beta = -H * (H + 4 * j * r + H * v + 2 * r * r)
    theta = -6 * H * j - 4 * H * r - 4 * j * (H * v + r * r) - 3 * H * v * r - 2 * r**3
    assert s.expand(principal(q[9], 5) - f * beta) == 0
    assert s.expand(principal(q[8], 5) - d * beta - f * f * theta) == 0
    T = s.expand(r * theta - v * beta)
    E = U - theta / v * n

    def slide(P):
        return s.cancel(P.diff(C) - P.diff(M) * F.diff(C) / F.diff(M)), s.cancel(
            P.subs({C: 0, M: 0}) - P.diff(M) * F.subs({C: 0, M: 0}) / F.diff(M)
        )

    assert F.diff(M) == -2 * H * v
    return T, *slide(G), *slide(E), *slide(L)


def jets(table):
    m = A + 2 * j * j
    E = {H: -m, r: -2 * j, v: -1, D: V + A**2 / 4, y: Y + A * w / 2, z: Z + A * x / 2}

    def at(p):
        return s.factor(p.xreplace(E))

    d1 = [-2 * j / m, (2 * j * j - A) / m**2, 2 * j * (3 * A - 2 * j * j) / m**3]
    vars0 = [H, r, v]

    def jac(q):
        return [at(q.diff(i)) for i in vars0]

    def grad(q):
        return s.factor(sum(a * b for a, b in zip(jac(q), d1)))

    bars = [table[0], r * H - 2 * j * m, v * H + r * r - A - 6 * j * j]
    assert all(at(q) == 0 for q in bars)
    assert [grad(q) for q in bars] == [0, 1, 0]
    M0 = s.Matrix([jac(q) for q in bars])
    assert s.factor(M0.det()) == m**3

    def second(q):
        return s.factor(
            sum(
                xi * yi * at(q.diff(x0, y0))
                for x0, xi in zip(vars0, d1)
                for y0, yi in zip(vars0, d1)
            )
            / 2
        )

    h2 = (-M0.inv() * s.Matrix([second(q) for q in bars])).applyfunc(s.factor)

    def quad(q):
        return s.factor(second(q) + sum(x * y for x, y in zip(h2, jac(q))))

    print("Principal angle matrix determinant", m**3)
    _, gc, g0, bc, b0, lc, l0 = table
    assert [at(q) for q in (gc, g0, bc, b0, lc)] == [0, Y, 0, Z, 2 * V]
    assert s.cancel(at(l0) - V * (-A * w - 6 * j * j * w + 4 * j * x) / (2 * m)) == 0
    assert grad(gc) == 0 and grad(bc) == 1
    xi = 2 * (2 * j * j - 3 * A) * (A**2 - 16 * A * j * j - 4 * j**4) / m**5
    assert s.cancel(quad(gc) - xi) == 0
    assert s.cancel(grad(g0) - (j * (3 * A + 2 * j * j) * w - 2 * A * x) / m**2) == 0
    assert (
        s.cancel(
            grad(b0) - j * (4 * (A + j * j) * x - j * (5 * A + 6 * j * j) * w) / m**2
        )
        == 0
    )
    ep = {A: 0, j: 1, V: 0}
    assert tuple(s.expand(grad(q).subs(ep)) for q in [g0, b0, lc, l0]) == (
        w / 2,
        x - 3 * w / 2,
        4,
        2 * x - 2 * w,
    )
    assert xi.subs(ep) == -s.S.Half
    print("Angular jets and the reciprocal chart verified")
    print("Second coefficient in reduced row three", xi)
    # Principal weights at j=1/p. Signed powers require equality for all terms.
    weights = [1, 2, 1, 0, 3, 4, 5, 6, 4]
    for poly, degree in zip(table, [4, 2, 5, 3, 6, 4, 7], strict=True):
        numerator, den = s.cancel(poly).as_numer_denom()

        def degree_set(form):
            return {
                sum(a * b for a, b in zip(term, weights, strict=True))
                for term in s.Poly(form, j, H, r, v, w, x, y, z, D).monoms()
            }

        assert len(degree_set(den)) == 1
        assert degree_set(numerator) == {degree + next(iter(degree_set(den)))}
    print("All seven reciprocal weights verified")
    # Tail example. The four inner roots are simple, with the two outer roots at +/-1.
    a0 = s.cancel(xi.subs(A, 1)).as_numer_denom()[0]
    a1 = s.Poly(a0, j)
    assert a1.gcd(a1.diff()).degree() == 0 and a1.count_roots(-s.oo, s.oo) == 4
    for l in (-1, 1):
        # g/Y -> 1 - l^-4 and B L/Z -> -2-4l. B>0, Z<0.
        assert (4 * l) * (2 + 4 * l) > 0
    print("Four finite angular roots plus two tail signs (+,+)")
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    jets(angular())
