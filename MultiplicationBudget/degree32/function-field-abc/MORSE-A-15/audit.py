"""Independent sign audit, python-flint 0.9.0. Run with python -B audit.py"""

import itertools
import sys

from flint import acb, acb_mat, acb_poly, arb, ctx
from flint import fmpq as Q
from flint import fmpq_poly as Poly
from slices import a, b, build, g, l, one, r0, s0, t, zero


def product(x, y):
    return [
        sum(
            (
                x[i] * y[n - i]
                for i in range(max(n - len(y) + 1, 0), min(n + 1, len(x)))
            ),
            zero,
        )
        for n in range(len(x) + len(y) - 1)
    ]


def series(f, h, n):
    # Laurent quotient at infinity, downward from deg f - deg h.
    y = []
    assert h[-1] == 1
    for i in range(n):
        y.append(
            (f[-i - 1] if i < len(f) else zero)
            - sum((h[-j - 1] * y[i - j] for j in range(1, min(i + 1, len(h)))), zero)
        )
    return y


def pol(f, h):
    return list(reversed(series(f, h, len(f) - len(h) + 1)))


def equations():
    K = t
    S, R = [one * i for i in s0], [one * i for i in r0]
    e = [zero, b, a, zero, one]
    ee = product(e, e)
    T = series(S, product(ee, e), 6)[-1]
    B = series(S, ee, 10)[-1]
    L = K * T * l - (K * B + R[15]) / 2
    # Exact equations from the logarithmic stationary potential.
    U = e.copy()
    U[0] = l
    V = product(U, U)
    V[0] -= K / 4
    left = series(product(U, R), S, 7)
    right = series(product(U, S), V, 16)
    W = [left[i + 4] - K * right[i + 13] for i in range(3)]
    assert all(
        W[i].derivative(j + 1) == W[j].derivative(i + 1)
        for i in range(3)
        for j in range(3)
    )
    # Independent evaluation of the translated residues K^3 P.
    Z = pol(S, e)
    for i, r in enumerate(pol(S, ee)):
        Z[i] -= l * r
    Z = [K * K * r for r in Z]
    Z[3] += K * L
    for i in (0, 1, 2):
        Z[i] = zero
    Z[4] = g
    m = [r // (2 * K**2) for r in pol(product(Z, Z), S)]
    m[0] -= K**3 / 8
    sm, mm = product(S, m), product(m, m)

    def P(i):
        return (
            K**3 * (R[i] if i < 16 else 0)
            - 2 * K**2 * sm[i]
            - K * (mm[i] if i < len(mm) else 0)
            + product(Z, Z)[i]
        )

    assert all(not P(i) for i in range(15, 25))
    for i in (2, 1, 0):
        Z[i] = -P(i + 12) // (2 * K**2)
        assert not P(i + 12)
    x, y = S[14], S[13]
    assert P(11) == K**3 * W[0]
    assert P(10) == K**3 * W[1]
    assert P(9) == K**3 * (W[2] - (a - x) * W[0])
    h = P(8)
    C = (y - 4 * b) * P(10) - (x - 4 * a) * P(9)
    Y = P(7) - 2 * b * P(10) - 2 * a * P(9)
    assert Y.derivative(0) == 2 * K * L
    assert h.derivative(0).derivative(0) == 2
    F = W[0] + 2 * l * L
    return W, h, L, T, B, F, C, Y.subs({0: 0})


def compare(data, k):
    W, h, L, T, B, F, C, Y = data
    w0, G, L0, h0, F3, T0, B0, _, _ = build(k, s0, r0)
    at = lambda z: z.subs({4: k})
    assert [at(z) for z in W] == w0 and at(h) == h0 and at(L) == L0
    assert at(F) == G[0] * k and at(C) == G[2] * k**4 and at(Y) == F3 * k
    assert T == T0 and B == B0


def reciprocal(data):
    _W, _h, _L, T, B, F, C, Y = data

    # t is now 1/K. lambda=(B+tau*t)/(2T).
    def sub(z, n, m):
        return sum(
            q
            * t ** (n - e[4])
            * b ** e[2]
            * a ** e[3]
            * (B + r0[15] * t) ** e[1]
            * (2 * T) ** (m - e[1])
            for e, q in z.terms()
        )

    return [sub(F, 2, 2) // T, sub(C, 5, 2), sub(Y, 5, 3)]


def uni(f):
    d = [Q(0)] * (f.degrees()[3] + 1)
    for e, q in f.terms():
        assert sum(e) == e[3]
        d[e[3]] = q
    return Poly(d)


def eliminate(rows, T=None):
    j = 1 if T is None else 4
    r, s, u = rows

    def res(z):
        h = r.resultant(z, j)
        if T is not None:
            while True:
                f, w = divmod(h, T)
                if w:
                    break
                h = f
        return h

    v1, v2, v3 = map(res, (s, u, s + u))
    p1 = uni(v1.resultant(v2, 2))
    p2 = uni(v1.resultant(v3, 2))
    d = p1.gcd(p2)
    old = d.gcd(d.derivative())
    d = d // old
    d = d // d.gcd(old)
    assert (
        d.degree() == (108 if j == 1 else 244) and d.gcd(d.derivative()).degree() == 0
    )
    return d, v1, v2


def ev(f, abc, hole=None):
    # Legible common code for both W and G.
    pows = [[acb(1)] for _ in range(5)]
    for k, v in zip((1, 2, 3, 4), (abc[0], abc[1], abc[2], abc[0])):
        if k != hole:
            for j in range(f.degrees()[k]):
                pows[k].append(pows[k][-1] * v)
    out = [acb(0) for _ in range(f.degrees()[hole] + 1 if hole is not None else 1)]
    for e, v in f.terms():
        assert not e[0]
        y = acb(v)
        for j in (1, 2, 3, 4):
            if j != hole:
                y *= pows[j][e[j]]
        out[e[hole] if hole is not None else 0] += y
    return acb_poly(out) if hole is not None else out[0]


def sg(x):
    assert x > 0 or x < 0
    return 1 if x > 0 else -1


def candidates(rows, elim, j):
    d, v1, v2 = elim
    rs = d.complex_roots()
    assert len(rs) == d.degree()
    for x, m in rs:
        assert m == 1 and (x.imag == 0 or not x.imag.contains(0))
        z = [0, 0, x]
        yy = ev(v1, z, 2).roots(tol=1e-42, maxprec=ctx.prec)
        test = ev(v2, z, 2)
        z[1] = min(yy, key=lambda y: abs(test(y)).mid())
        ll = ev(rows[0], z, j).roots(tol=1e-42, maxprec=ctx.prec)
        z[0] = min(ll, key=lambda l0: abs(ev(rows[1], [l0, z[1], x])).mid())
        yield x.imag == 0, z


def check_boxes(rows, T=None):
    j = 1 if T is None else 4
    elim = eliminate(rows, T)
    dd = [[f.derivative(i) for i in (j, 2, 3)] for f in rows]

    def jac(z):
        return acb_mat([[ev(g, z) for g in col] for col in dd])

    def vals(z):
        return acb_mat([[ev(f, z)] for f in rows])

    As = []
    I = acb_mat([[int(i == j) for i in range(3)] for j in range(3)])
    for isreal, zz in candidates(rows, elim, j):
        z = [acb(v.real.mid()) if isreal else v.mid() for v in zz]
        for _ in range(2):
            dz = jac(z).solve(vals(z))
            z = [(z[i] - dz[i, 0]).mid() for i in range(3)]
        scale = arb(0, 2**-96)
        delta = acb(scale, scale)
        box = [v + delta for v in z]
        assert all(not x.overlaps(box[2]) for x in As)
        As.append(box[2])
        J = jac(box)
        assert not J.det().contains(0)
        A = jac(z).inv().mid()
        bound = -A * vals(z) + (I - A * J) * acb_mat([[delta]] * 3)
        assert all(delta.contains_interior(v) for v in bound.entries())
        if T is not None:
            assert not (box[0] * ev(T, box)).contains(0)
        if isreal:
            assert all(v.imag == 0 for v in z)
            yield [acb(v.real) for v in box], sg(J.det().real)
        else:
            assert not box[2].imag.contains(0)
    assert len(As) == elim[0].degree()


def test(keys):
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    data = equations()
    W, h, L, T, _B, _F, _C, Y = data
    for k in keys:
        compare(data, k)
    ctx.prec = 640
    pos = []
    total = 0
    for z, d in check_boxes(reciprocal(data), T):
        total += 1
        si = sg(z[0].real)
        ts = sg(ev(T, z).real)
        if si == 1:
            pos.append((1 / z[0].real, -d, -d * ts))
    print("G total, real, positive", 244, total, len(pos), flush=True)
    assert (total, len(pos)) == (30, 15)
    print("      K           G0     G1")
    for k, g0, g1 in sorted(pos, key=lambda v: float(v[0])):
        print(f"{float(k):12.7g} {g0:6} {g1:6}")
    positive = sorted(pos, key=lambda v: float(v[0]))
    for w, v in itertools.pairwise(positive):
        assert w[0] < v[0]
    profile = [2 * sum(v[2] for v in positive[i:]) for i in range(len(positive) + 1)]
    assert profile == [2, 4, 6, 8, 6, 4, 2, 4, 2, 4, 2, 0, 2, 0, -2, 0]
    assert positive[2][0] < Q(1, 20) < Q(1, 5) < positive[3][0]
    print("nu from left to right", profile)
    assert sum(row[2] for row in pos) == 1 and sum(row[1] for row in pos) == -3
    for sign, n, index in [(1, 5, -2), (-1, 10, -4)]:
        group = [g0 for _, g0, g1 in pos if g0 * g1 == sign]
        assert len(group) == n and 2 * sum(group) == index
        print("sign(T), G points, index", sign, n, index)
    # 4L^2 h(-F3/(2L)), times K^2. Y = KF3.
    H = (
        4 * t * t * L**2 * h.subs({0: 0})
        - 2 * t * L * Y * h.derivative(0).subs({0: 0})
        + Y**2
    )
    expect = {
        1: (14, 8, 1, 3, 6, 4, -2),
        2: (14, 7, 2, 2, 4, 5, 1),
        4: (10, 2, 1, 1, 2, 8, 6),
        8: (10, 0, 1, 1, 2, 10, 8),
        16: (10, -2, 2, 0, 0, 12, 12),
        32: (8, -2, 1, 1, 2, 12, 10),
        64: (6, -3, 0, 0, 0, 11, 11),
    }
    print(
        "       k    Wreal       Xi       G0       G1       nu       B+       B-   Lambda"
    )
    for k in keys:

        def at(z, k=k):
            return z.subs({4: k})

        w, xi, lam = 0, 0, 0
        for z, d in check_boxes([at(f) for f in W]):
            w += 1
            ell = sg(ev(at(L), z).real)
            lam += ell * d
            if sg(ev(at(H), z).real) < 0:
                xi += ell * d
        g0 = sum(v[1] for v in pos if sg(v[0] - k) > 0)
        g1 = sum(v[2] for v in pos if sg(v[0] - k) > 0)
        # n=4, chi=0, rho=1, epsilon=-1. Sum the groups directly.
        plus = 0 + 2 + 7 + 0 + 2 + 1 - 4 - xi + g0 + g1
        minus = -2 + 2 + 7 + 4 + 0 + 1 - 4 - xi + g0 - g1
        row = (w, xi, g0, g1, plus - minus, plus, minus)
        print(" ".join(f"{n:8}" for n in (k, *row, lam)), flush=True)
        assert row == expect[k]
        assert lam == {1: 10, 2: 10, 4: 6, 8: 2, 16: 2, 32: 0, 64: -2}[k]


if __name__ == "__main__":
    test(
        list(map(int, sys.argv[1:])) if len(sys.argv) > 1 else [1, 2, 4, 8, 16, 32, 64]
    )
