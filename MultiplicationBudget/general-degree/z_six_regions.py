"""Signed counts on the six domains of the positive K curve.
Python 3.9+ and python-flint. The data use the a_g_small seed convention.
All univariate root isolations and sign tests use certified Arb balls.
"""

if not __debug__:
    raise RuntimeError("enable assertions")
from random import Random

from flint import arb, ctx
from flint import fmpq as Q
from flint import fmpq_mpoly_ctx as MC
from flint import fmpq_poly as P

ctx.prec = 300


def sg(x):
    if x > 0:
        return 1
    if x < 0:
        return -1
    raise ValueError(x)


def roots(P):
    r = P.complex_roots()
    assert len(r) == P.degree()
    out = []
    for a, m in r:
        assert m == 1
        if a.imag == 0:
            out.append(a.real)
        else:
            assert abs(a.imag) > 0
    return out


def ev(poly, x):
    return sum(arb(c) * x**i for i, c in enumerate(poly))


def lm(poly, power, H):
    d = poly.to_dict()
    vals = [Q(0)] * (1 + max(i - j + power for i, j in d))
    for (i, j), c in d.items():
        assert i - j + power >= 0
        vals[i - j + power] += c * H**j
    return P(vals)


def run(seed, r7=None, prt=True):
    rnd = Random(seed)
    pt = {j: rnd.choice([-3, -2, -1, 1, 2, 3]) for j in range(7, 35)}
    if r7 != None:
        pt[26] = r7
    S = [1, 0] + [pt[j] for j in range(21, 6, -1)]
    Z = [pt[j] for j in range(34, 25, -1)]
    for i in range(9):
        Z[i] -= sum(S[j] * Z[i - j] for j in range(1, i + 1))
    tau = Z[0]
    x, y = S[2:4]
    H = x * y - Q(4, 3) * S[5]
    assert H and tau and y
    h, t, yy = map(sg, [H, tau, y])
    p, q = MC.get(["p", "q"]).gens()

    def vals(a, b):
        d = [1]
        for i in range(1, 16):
            d.append(
                S[i] - (a * d[i - 2] if i >= 2 else 0) - (b * d[i - 3] if i >= 3 else 0)
            )
        e = [1]
        for i in range(1, 12):
            e.append(
                d[i] - (a * e[i - 2] if i >= 2 else 0) - (b * e[i - 3] if i >= 3 else 0)
            )
        f = [1]
        for i in range(1, 8):
            f.append(
                e[i] - (a * f[i - 2] if i >= 2 else 0) - (b * f[i - 3] if i >= 3 else 0)
            )
        W = [1, 0, a, b]
        A = sum(W[i] * Z[4 - i] for i in range(4))
        V = sum(W[i] * W[j] * Z[8 - i - j] for i in range(4) for j in range(4))
        return d, e, f, W, A, V

    def direct(a, b, lam, s):
        # Direct Laurent calculation with the constant included in f.
        den = [1, 0, a, b, lam]

        def divide(row):
            c = []
            for i, w in enumerate(row):
                c.append(w - sum(den[j] * c[i - j] for j in range(2, min(i, 4) + 1)))
            return c

        d = divide(S)
        e = divide(d)
        f = divide(e)

        def W(i):
            return (
                s * sum(den[j] * Z[4 + i - j] for j in range(5))
                - d[13 + i]
                - f[5 + i] / (4 * s)
            )

        assert 0 in e[9] + tau * s and 0 in W(0)
        assert 0 in (y - 4 * b) * W(1) - (x - 4 * a) * W(2)
        z = s * sum(
            den[j] * den[k] * Z[8 - j - k] for j in range(5) for k in range(5)
        ) - Q(tau, 4)
        return z + 2 * (x - 4 * a) * W(2)

    d, e, f, _, A, V = vals((x - p) / 4, (y - q) / 4)
    B = lm(e[9], 3, H)
    N = lm(A * e[9] + tau * d[13], 4, H)
    bprim = P([c * (i - 3) for i, c in enumerate(B)])
    assert (B.degree(), bprim.degree(), N.degree()) == (6, 6, 9)
    assert B[0] and N[0]
    b_roots = roots(B)
    n = len(b_roots)
    W = 0
    js = jsp = jc = jcp = 0
    for P0 in roots(bprim):
        v = ev(B, P0) / P0**3
        b2 = ev(bprim.derivative(), P0) / P0**4
        if sg(v * tau) > 0:
            W += sg(P0 * v * b2)
        else:
            s = -h * sg(b2 * ev(N, P0))
            js += s
            jsp += sg(P0) * s
    nplus = sum(sg(v) > 0 for v in b_roots)
    kplus = int(-tau * y > 0) + int(tau * H > 0)
    assert W == kplus - nplus + (n - 2) // 2
    for P0 in roots(N):
        Q0 = arb(H) / P0
        d, e, f, D, A, V = vals((x - P0) / 4, (y - Q0) / 4)
        s = -e[9] / tau
        if sg(s) < 0:
            continue

        def wd(i, s=s, D=D, d=d, e=e, f=f, P0=P0, Q0=Q0):
            return [
                s * sum(D[j] * Z[4 + i - j] for j in range(4))
                - d[13 + i]
                - f[5 + i] / (4 * s),
                s * Z[i] + e[9 + i] + 3 * (P0 if i == 1 else Q0) / (4 * s),
                -f[5 + i],
                (P0 if i == 1 else Q0),
            ]

        # q_i/K coefficients: first derivative of T is -3*res X^i S/e^4 = -3*(p or q)
        wb, wa = wd(1), wd(2)
        e0, d0, c = [Q0 * a - P0 * b for a, b in zip(wb, wa)][:3]
        assert sg(c)
        disc = d0 * d0 - 4 * c * e0
        if sg(disc) < 0:
            continue
        y0 = [s * V - tau / (4 * arb(1)), 2 * s * A, s * tau, 0]
        Y = [v + 2 * P0 * w for v, w in zip(y0, wa)]
        g = c * c * Y[1] - c * d0 * Y[2] + (d0 * d0 - c * e0) * Y[3]
        z = c * c * Y[0] - c * e0 * Y[2] + d0 * e0 * Y[3]
        # Independent oriented sign sum over the two real roots.
        cut = 0
        for lam in [(-d0 + disc.sqrt()) / (2 * c), (-d0 - disc.sqrt()) / (2 * c)]:
            yv = sum(v * lam**i for i, v in enumerate(Y))
            assert sg(yv) == sg(direct((x - P0) / 4, (y - Q0) / 4, lam, s))
            cut -= sg(P0 * ev(N.derivative(), P0) * (2 * c * lam + d0) * yv)
        if sg(c * (c * z * z - d0 * z * g + e0 * g * g)) < 0:
            w = -2 * sg(P0 * ev(N.derivative(), P0) * c * g)
            assert w == cut
            jc += w
            jcp += w * sg(P0)
        else:
            assert cut == 0
    g0 = 2 + js + jc
    g1 = (n - 2) * h // 2
    twice = 2 * t + yy - h * W + h * (-1 + jsp + jcp)
    assert twice % 2 == 0
    DD = twice // 2
    if prt:
        print(seed, pt[26], h, t, yy, n, g0, g1, DD, "eta", js, jc, jsp, jcp, W)
    assert (g1 + h * g0 + 2 * DD) % 4 == 0

    def axiscut(i):
        # i=1 cuts p, varies b ; i=2 cuts q, varies a
        v, s = MC.get(["v", "s"]).gens()
        a, b = (Q(x, 4), v) if i == 1 else (v, Q(y, 4))
        d, e, f, D, A, V = vals(a, b)
        T = -Q(3, 4) * H
        lam = (e[9] + tau * s) / (2 * T)
        phi = 4 * T * s * (s * A - d[13] + T * lam**2) - T * T
        y0 = s * (V + 2 * lam * A + tau * lam**2) - Q(tau, 4)
        gv = (
            s * (sum(D[j] * Z[4 + i - j] for j in range(4)) + lam * Z[i])
            - d[13 + i]
            + lam * e[9 + i]
            - f[5 + i] * (2 * lam**2 + (s * A - d[13]) / T)
        )
        u = (y if i == 1 else x) - 4 * v

        def co(A, j):
            return P([A[(i, j)] for i in range(A.degrees()[0] + 1)])

        f0, f1, f2, f3 = [co(phi, j) for j in range(4)]
        g0, g1, g2 = [co(gv, j) for j in range(3)]
        L0 = f0 * g2 * g2 - f2 * g2 * g0 + f3 * g1 * g0
        L1 = f1 * g2 * g2 - f2 * g2 * g1 + f3 * (g1 * g1 - g2 * g0)
        E = co(phi.resultant(gv, 1), 0)
        assert E.degree() == (20 if i == 1 else 22)
        assert E.gcd(L1).degree() == 0 and E.gcd(g2).degree() == 0
        J = phi.derivative(1) * (u * gv).derivative(0) - phi.derivative(0) * (
            u * gv
        ).derivative(1)

        def val(A, v, s):
            return sum(arb(c) * v**i * s**j for (i, j), c in A.to_dict().items())

        vi = Q((y if i == 1 else x), 4)
        rp = P([q(vi) for q in (f0, f1, f2, f3)])
        assert E(vi) and rp.degree() == 3
        xs = [(arb(vi), s, True) for s in roots(rp)]
        xs.extend((v, -ev(L0, v) / ev(L1, v), False) for v in roots(E))
        cut = plus = minus = 0
        for xi, z, origin in xs:
            if sg(z) < 0:
                continue
            aval, bval = (Q(x, 4), xi) if i == 1 else (xi, Q(y, 4))
            assert sg(val(y0, xi, z)) == sg(direct(aval, bval, val(lam, xi, z), z))
            S0 = sg(val(J, xi, z) * val(y0, xi, z))
            cut += S0
            if not origin:
                if sg(val(u, xi, z)) > 0:
                    plus += S0
                else:
                    minus += S0
        if prt:
            print("axis", i, E.degree(), len(xs), cut, plus, minus)
        return cut, plus, minus

    ap = axiscut(1)
    aq = axiscut(2)
    gp = 2 * t + yy - h * W - ap[0]
    gq = -1 - W - aq[0]
    gpq = 2 + h * g1 - ap[1] + ap[2] - aq[1] + aq[2]
    assert (gp + g1) % 2 == 0 and (gq + g1) % 2 == 0
    assert (g1 + gp + gq + gpq) % 4 == 0, (g1, gp, gq, gpq)
    if prt:
        print("weights", gp, gq, gpq)
    # The sign of T equals h on two domains, and -h on four.
    sector = {}
    for ep in [1, -1]:
        d = g1 + h * g0 + 2 * ep * DD
        assert d % 4 == 0
        sector[(h, ep, h * ep)] = d // 4
        for eq in [1, -1]:
            qsum = g1 + ep * gp + eq * gq + ep * eq * gpq
            assert qsum % 4 == 0
            sector[(-h, ep, eq)] = qsum // 4 - (d // 4 if ep * eq == h else 0)
    assert sum(sector.values()) == g1
    assert sum(et * w for (et, ep, eq), w in sector.items()) == g0
    return (n, g0, g1, DD, gp, gq, gpq, tuple(sector.values()))


if __name__ == "__main__":
    for seed, old in zip(
        [44, 45, 46, 47, 48, 49, 50, 52, 53, 54], [2, -2, 1, -1, 3, 4, -1, 4, 1, 4]
    ):
        data = run(seed, prt=False)
        assert data[1] == old
        print(seed, *data)
    checked = {
        3: (-1, 0, -1, 1, 1, 0),
        4: (-1, 1, -1, 1, 1, -1),
        10: (0, 0, 0, 0, -1, 1),
        70: (0, 0, 0, 0, 0, 0),
    }
    for seed, expected in checked.items():
        data = run(seed, prt=False)
        assert data[:3] == (2, 0, 0) and data[-1] == expected
        print(seed, *data)
    print("PASS")
