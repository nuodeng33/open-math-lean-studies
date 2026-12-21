"""Independent coefficient-lifting audit in rho, with unnormalized marks.

The exact limiting data come from paired_jet.skeleton. Everything concerning
the perturbed factors and the Jacobian is recomputed in ordinary powers of
rho at X=x/rho, using different coordinates on both real markings.
"""

from flint import arb as A
from flint import arb_mat as Matrix
from flint import arb_poly as Poly
from flint import ctx

from paired_jet import skeleton

ctx.prec = 750
I = A(1)
Z = A(0)
x = Poly([0, 1])
H = x**14 + x**6 + x**4 + x**3
u = x**7
Q = x**4 + 2 * x**3


def seed(z):
    p = z[4]
    k = z[1]
    m = x**28 + I / 2 * x**14 + k - I / 8
    j = x**21 + k * x**7
    F0 = m + j
    G0 = m - j
    cols = [x**i * v for v in (G0, F0) for i in range(21)] + [x**i for i in range(7)]
    inv = Matrix([[v[i] for v in cols] for i in range(49)]).inv()
    data = z.copy()
    gamma = -k * (8 * k * k + 4 * k - I) / (4 * (2 * k - I))
    zeta = -(4 * k - I) / (2 * (2 * k - I))
    for idx in (4, 10):
        data[idx + 2] = zeta * z[idx + 1] / (p * gamma)
    return F0, G0, inv, data


def compute(seed, base, dir, db=0, dc=0):
    F0, G0, inv, zz = seed
    z = [Poly([v, w]) for v, w in zip(zz, dir)]
    l, k, t, Theta = z[:4]
    h = x
    j0 = l * (I / 2 - k)
    m0 = k + l * l * (I / 2) - I / 8
    delta = j0 * j0 - m0 * m0
    beta = 2 * (k * j0 - l * m0)
    omega = k * k + 2 * l * j0 - l * l - m0
    ne = 56
    rhs = [Poly([]) for i in range(ne + 1)]

    def normalized(inpol, exponent, times=None):
        if times is None:
            times = Poly([1])
        for j, q in enumerate(inpol.coeffs()):
            for d, a in enumerate(times.coeffs()):
                n = exponent - j + 7 * d
                if 0 <= n <= ne:
                    rhs[n] += q * a * x**j

    normalized(base, 56)
    normalized(4 * x**17, 42, Theta)
    normalized(4 * db * Q * x**35 + 4 * dc * x**31, 63)
    normalized(Poly([-1]), 0, delta)
    normalized(-(x**7), 7, beta)
    normalized(-H, 14, omega)
    F = [F0]
    G = [G0]
    W = [Poly([])]
    for n in range(1, ne + 1):
        # No series in R is used, and the corrections at each positive
        # order are obtained from one ordinary 49 by 49 matrix.
        r = rhs[n] - sum((F[j] * G[n - j] for j in range(1, n)), Poly([]))
        assert r.degree() <= 48
        d = (inv * Matrix([[r[i]] for i in range(49)])).entries()
        F.append(Poly(d[:21]))
        G.append(Poly(d[21:42]))
        W.append(Poly(d[42:]))

    def recover(fs, j, start=0):
        def coeff(i):
            n = 7 * (i + start) - j
            return fs[n][j] if 0 <= n <= ne else Z

        return Poly([coeff(i) for i in range(9)])

    def shift(v, r):
        return Poly([v[i] for i in range(r, 10)])

    f = [recover(F, j) for j in range(29)]
    g = [recover(G, j) for j in range(29)]
    C = [(recover(F, 14 + j, 3) - recover(G, 14 + j, 3)) * (I / 2) for j in range(8)]
    C[0] -= shift(l, 1)
    assert (C[7] - I).coeffs() == []
    Ah = [recover(W, j, 2) - shift(beta * C[j], 1) for j in range(7)]
    T = [Poly([]) for j in range(5)]
    T[3] = 2 + h * t
    T[4] = Poly([1])

    def square(v):
        return [
            sum(
                (v[i] * v[j - i] for i in range(len(v)) if 0 <= j - i < len(v)),
                Poly([]),
            )
            for j in range(2 * len(v) - 1)
        ]

    out = []
    for idx in (4, 10):
        p, L, y, t4, t2, t1 = z[idx : idx + 6]
        U = [h * h * H[i] + (h * L * C[i] if i <= 7 else 0) for i in range(15)]
        V = [h * p * c for c in C]
        for i in range(7):
            V[i] += h * h * y * Ah[i]
        V[1] += h**3 * t1
        V[2] += h**3 * t2
        V[3] += h**3 * t4 * T[3]
        V[4] += h**3 * t4
        U2 = square(U)
        V2 = square(V)
        res = [U2[i] - (f[i] + g[i]) * (I / 2) - L * (f[i] - g[i]) for i in range(29)]
        for i in range(15):
            res[i] -= V2[i]
        assert all(res[i][j].contains(0) for i in range(15, 29) for j in range(8))
        for i in range(7):
            res[i] -= res[14] * H[i] + res[7] * C[i]

        def reduced(i, res=res):
            return Ah[6] * res[i] - res[6 + i // 7 * 7] * Ah[i % 7]

        rr = [(res[13], 3)]
        for i in (11, 9, 8, 12):
            rr.append((reduced(i), 4))
        rr += [
            (reduced(10) - T[3] * reduced(11) - 2 * reduced(12), 5),
            (reduced(5), 3),
            (reduced(3) - T[3] * reduced(4) - 2 * reduced(5), 4),
        ]
        for w, b in rr:
            assert all(w[i].contains(0) for i in range(b + 1)), (idx, len(out), w[b])
            out.append((w[b + 1], w[b + 2]))
    return tuple(list(t) for t in zip(*out))


def audit(z, base):
    st = seed(z)
    zd = [Z] * 16
    v = compute(st, base, zd)[0]

    def delta(w):
        return [a - b for a, b in zip(w, v)]

    jac = []
    for j in range(16):
        d = zd.copy()
        d[j] = I
        jac.append(delta(compute(st, base, d)[0]))
    inv = Matrix(jac).transpose().inv()
    solve = lambda w: (-inv * Matrix([[t] for t in w])).entries()
    z1 = solve(v)
    b, c = compute(st, base, z1)
    assert all(q.contains(0) for q in b) and z1[3].contains(0)
    z2 = solve(c)
    grad = []
    for db, dc in [(1, 0), (0, 1)]:
        grad.append(solve(delta(compute(st, base, zd, db, dc)[0]))[3])
    print("Theta_2", z2[3].str(16), "gradient", [q.str(12) for q in grad])
    return z2[3], grad


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    B0, C0, starts = skeleton()
    base = x**56 + 4 * (x**6 + x**4 + x**3) * x**42 + 4 * B0 * x**35 + 4 * C0 * x**28
    found = [audit(z, base) for z in starts]
    assert -105 < found[0][0] < -104 and -99 < found[1][0] < -98
    assert 3 < 1000 * Matrix([v[1] for v in found]).det() < 4
    print("PASS")
