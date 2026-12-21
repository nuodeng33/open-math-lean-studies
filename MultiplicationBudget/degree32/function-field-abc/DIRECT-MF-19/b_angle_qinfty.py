"""B angle at q infinity with pq/h unbounded, supplementary exact calculations."""

import b_angles as ang
from b_angle_escape import Psi, b, r, s, x, z

u, y, j, p = s.symbols("u y j p")


def wg(P, n):
    return s.expand(
        sum(
            k * u ** (n - i - 2 * l - 2 * m - 3 * p) * x**i * r**l * z**m * b**p
            for (i, l, m, p), k in s.Poly(P, x, r, z, b).terms()
        )
    )


L = wg(b**2 + (4 - 6 * z) * b - z**3 + 6 * z**2 - 5 * z + 1, 6)
psi = wg(256 * Psi, 6) - L
M = s.Matrix(
    [
        [
            wg(2 * (-3 * b * z + 6 * b + 6 * z**2 - 10 * z + 3), 5),
            wg(-6 * b - 3 * z**2 + 12 * z - 5, 4),
        ],
        [wg(-6 * b - 3 * z**2 + 12 * z - 5, 4), wg(2 * (b - 3 * z + 2), 3)],
    ]
)
g = s.Matrix([wg(4 * b + z**3 - 5 * z + 2, 6), wg(-3 * b + 4 * z - 2, 5)])
R0 = wg(2 * b - 2 * z + s.Rational(6, 7), 7)
U = s.Matrix([x, r])
V = s.Matrix([y, j])
R = R0 + g.dot(U)


def extra(tau):
    f = 8 * (p * R + V.dot(M * U + g)) - 2 * (psi + tau * L)
    m = M.subs({u: 0, z: 1})
    U0 = (-m.inv() * g.subs({u: 0, z: 1})).applyfunc(s.factor)
    sub = {u: 0, z: 1, x: U0[0], r: U0[1]}
    V0 = p * U0 + m.inv() * s.Matrix([psi.diff(v).subs(sub) for v in [x, r]]) / 4
    sub.update({y: V0[0], j: V0[1]})
    eqs = [s.cancel(f.diff(v).subs(sub)).as_numer_denom()[0] for v in (u, z, b)]
    a, b0 = s.linear_eq_to_matrix(eqs, p)
    dets = [a[i] * b0[i - 1] - a[i - 1] * b0[i] for i in range(3)]
    assert s.degree(s.cancel(s.gcd_list(dets) / (4 * b**2 + 3) ** 3), b) == 0
    A = 3 * z**3 - 6 * z**2 + 9 * z - 4
    sub = {u: 1, b: -(z**2) / 2 + 2 * z - s.Rational(5, 6), r: 3 * z / 8}

    def red(P):
        return s.rem(P.expand(), A, z)

    eqs = [red(f.diff(v).subs(sub)) for v in [r, u, z, b]]
    a, b0 = s.linear_eq_to_matrix(eqs, p, y, j)
    de = red(a.row_join(b0).det(method="domain-ge"))
    dd = red(psi.diff(x).subs(sub))
    assert s.degree(s.gcd(A, s.resultant(de, dd, x)), z) == 0


def project(tau):
    a = ang
    Z, B, _ = a.ctx0.gens()
    D = a.dd
    X = a.rr
    R = a.fp(a.r1)
    L = a.dl
    a.fp(a.H * 7)
    W = a.fp(a.R * 7)
    P = s.Poly(3 * (256 * Psi), x, r, z, b, domain="ZZ")

    def fo(P, n):
        return sum(
            int(c) * (X**i) * (R**j) * (D ** (n - i - j)) * (Z**k) * (B**v)
            for (i, j, k, v), c in P.terms()
        )

    F = fo(P, 3) - 3 * L * D**3
    Mx = a.fp(a.M[0, 0])
    My = a.fp(a.M[1, 1])
    Mz = a.fp(a.M[0, 1])
    Fx = fo(P.diff(x), 2)
    Fr = fo(P.diff(r), 2)
    H1 = My * Fx - Mz * Fr
    H2 = Mx * Fr - Mz * Fx
    extra(tau)
    K = F + 3 * tau * L * D**3

    def st(i):
        return 6 * K * (D * W.derivative(i) - W * D.derivative(i)) - 7 * W * (
            D * K.derivative(i) - 3 * K * D.derivative(i)
        )

    f1, f2 = st(0), st(1)
    opts = []
    for i in [0, 1]:
        lo = a.op(f1.resultant(f2, 1 - i), i)
        fac = lo.factor()[1]
        opts.append([(x, n.degree()) for n, k in fac for x in a.re(n)])
        if i == 1:
            continue
        assert (
            a.op(W.resultant(W.derivative(1), "b0"))
            .gcd(a.op(W.resultant(W.derivative(0), "b0")))
            .degree()
            == 0
        )
        dd = a.op(D.resultant(K, 1))
        ww = a.op(W.resultant(K, 1))
        for n, k in fac:
            if n.degree() in [8, 38, 42]:
                assert k == 1
                v = D if n.degree() == 8 else W
                rx = dd if n.degree() == 8 else ww
                assert (rx % n).is_zero() and n.gcd(rx.derivative()).degree() == 0
                assert n.gcd(a.op(ang.lead(v, 1))).degree() == 0
            if n.degree() == 3:
                assert n == a.op(a.fp(a.a3))
    for z0, n0 in opts[0]:
        for b0, n1 in opts[1]:

            def ev(v, z0=z0, b0=b0):
                return a.ev(v, z0, b0)

            if not ev(f1).contains(0) or not ev(f2).contains(0):
                continue
            if n0 in (8, 38, 42):
                continue
            if n0 == 3:
                assert n1 == 3 and (b0 + z0**2 / 2 - 2 * z0 + a.fl.arb(5) / 6).contains(
                    0
                )
                continue
            d0 = ev(D)
            assert not d0.contains(0)
            h1 = ev(H1) / (3 * d0**3)
            h2 = ev(H2) / (3 * d0**3)
            if tau:
                assert not (h1 + 4).contains(0)
                continue
            x0, r0 = ev(X) / d0, ev(R) / d0
            assert not ev(W).contains(0)
            pv = ev(K) / (2 * d0**2 * ev(W))
            X0 = 1 + pv * x0 + h1 / 4
            v0 = 1 + 6 * x0 * X0 / 5
            f0 = -8 * v0**3 + 20 * v0**2 - 18 * v0 + 5
            m5 = (1 + h1 / 4) * (f0 + 2 * v0 * r0) + x0 * (
                80 * v0**2 - 120 * v0 + 60 - 192 * x0**2 - v0 * h2 / 2
            )
            assert not m5.contains(0)
    print("projected", tau, "PASS", flush=True)


def differences():
    import b_angle_qout as q

    Z, D, E = s.symbols("Z D E")
    b, fx, fy, _qx, Q, P, J, R = q.b, q.X, q.Y, q.x, q.f, q.P, q.J, q.r
    sub = {fx: (D + P * fy) / 8, J: (E + 8 * P * R) / 8, q.A: Z + 1}
    G1 = s.expand((8 * Q.diff(fy) - P * Q.diff(fx)).subs(sub))
    G2 = s.expand((Q.diff(R) - P * Q.diff(J)).subs(sub))
    assert s.expand(G1.diff(b) - ((-6 * Z + 12) * D - 6 * E - 24 * fy**2 + 480)) == 0
    assert s.expand(G2.diff(b) + 6 * D - 2 * E) == 0
    for ex in [G1, G2]:
        rest = ex.subs(b, 0)
        assert s.degree(rest, Z) <= 2 and s.degree(rest, P) <= 0
        assert s.Poly(rest, D, E).total_degree() <= 1
    A0, _F1, T = s.symbols("A0 F1 T")
    T1 = 336 * T**2 - 456 * T - 12 * fy**2 - 24 * Z + 216
    H1 = -4 * T**2 - 6 * T + 6 * Z + 6
    W5 = 8 * A0 + H1 * fy + 16 * T * R
    W6 = P * A0 + H1 * (fx - 1) + 2 * T * J - T1 / 4
    M1 = (
        D * A0
        + fy * (80 * T * T - 120 * T + 60 - 3 * fy**2)
        + 2 * T * (D * R - fy * E / 8)
    )
    assert s.expand((fx * W5 - fy * W6).subs(sub) - M1) == 0
    assert s.discriminant(80 * T * T - 120 * T + 60, T) < 0
    assert s.gcd(ang.a3, ang.red(ang.r)) == 1
    print("large w differences PASS", flush=True)


if __name__ == "__main__":
    differences()
    project(0)
    project(10)
