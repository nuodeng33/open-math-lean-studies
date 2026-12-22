"""Six-gate audit. Closed-form partials and a separate modular probe.

No imports from the investigated scripts. python-flint only.
"""

from math import comb, isqrt

from flint import nmod_mat, nmod_poly

P = 1000003
assert all(P % i for i in range(2, isqrt(P) + 1))


def rnd(n, seed):
    result = []
    for _ in range(n):
        seed = seed * 48271 % 2147483647
        result.append(seed % P)
    return result


def X(i):
    return nmod_poly([0] * i + [1], P)


def weak(c, vals):
    x = [X(i) for i in range(9)]
    u, v, z, h4, h2, h1, d, e, R, S, r4, r2, r1, r0 = vals[:14]
    H = x[8] + u * x[6] + v * x[5] + z * x[3] + h4 * x[4] + h2 * x[2] + h1 * x[1]
    L = x[4] + d * x[2] + e * x[1]
    T = H * L
    w = [2, 3, 5, 4, 6, 7, 2, 3, 20, 24, 28, 30, 31, 32]
    E = [x[i] for i in (4, 2, 1, 0)]
    C = R * T + S * H + r4 * x[4] + r2 * x[2] + r1 * x[1] + r0
    if c == "A":
        p = nmod_poly(vals[14:21], P)
        q = nmod_poly(vals[21:28], P)
        a, b, n4, n2, n1 = vals[28:33]
        M = H * H + H * p + q
        N = a * T + b * H + n4 * x[4] + n2 * x[2] + n1 * x[1]
        Y = M * M - N * N + C
        m, n = 2 * M, -2 * N
        dH = m * (2 * H + p) + n * (a * L + b)
        dL = n * a * H
        suffix = (
            [m * H * f for f in x[:7]]
            + [m * f for f in x[:7]]
            + [n * f for f in [T, H] + E[:3]]
        )
        w += list(range(8, 1, -1)) + list(range(16, 9, -1)) + [4, 8, 12, 14, 15]
    elif c == "B":
        b = vals[14]
        p = nmod_poly(vals[15:22], P)
        q = nmod_poly([0] + vals[22:28], P)
        a, n4, n2, n1, n0 = vals[28:33]
        M = H * H * (L + b) + H * p + q
        N = T + a * H + n4 * x[4] + n2 * x[2] + n1 * x[1] + n0
        Y = M * N + C
        dH = N * (2 * H * (L + b) + p) + M * (L + a)
        dL = N * H * H + M * H
        suffix = (
            [N * H * H]
            + [N * H * f for f in x[:7]]
            + [N * f for f in x[1:7]]
            + [M * f for f in [H] + E]
        )
        w += [4] + list(range(12, 5, -1)) + list(range(19, 13, -1)) + [4, 8, 10, 11, 12]
    else:
        b, a = vals[14:16]
        p = nmod_poly(vals[16:23], P)
        q = nmod_poly([0] + vals[23:29], P)
        n4, n2, n1, n0 = vals[29:33]
        M = H * H * (L * L + b * L + a) + H * p + q
        N = H + n4 * x[4] + n2 * x[2] + n1 * x[1] + n0
        Y = M * N + C
        dH = N * (2 * H * (L * L + b * L + a) + p) + M
        dL = N * H * H * (2 * L + b)
        suffix = (
            [N * H * H * L, N * H * H]
            + [N * H * f for f in x[:7]]
            + [N * f for f in x[1:7]]
            + [M * f for f in E]
        )
        w += [4, 8] + list(range(16, 9, -1)) + list(range(23, 17, -1)) + [4, 6, 7, 8]
    dH += R * L + S
    dL += R * H
    partials = (
        [dH * x[i] for i in (6, 5, 3, 4, 2, 1)]
        + [dL * f for f in [x[2], x[1]]]
        + [T, H]
        + E
        + suffix
    )
    assert Y.degree() == 32 and Y[32] == 1 and not Y[31]
    assert len(partials) == len(w) == 33 and all(f.degree() <= 30 for f in partials)
    return w, partials, Y


def matrix(partials):
    return nmod_mat([[int(f[i]) for i in range(31)] for f in partials], P)


def jac(c, x):
    return matrix(weak(c, x)[1][2:])


def interpolate(ts, vs):
    f, g = 0 * X(0), X(0)
    for t, v in zip(ts, vs):
        f += g * ((v - int(f(t))) * pow(int(g(t)), -1, P) % P)
        g *= X(1) - t
    return f


def probe(c):
    v = rnd(66, 879)
    W = weak(c, v)[0]
    d = sum(range(2, 33)) - sum(W[2:])
    r = 2 * d - 29
    ts, ds, zs = [], [], []
    t = 0
    while len(ts) < r + 4:
        t += 1
        assert t < r + 400
        pt = [(a + b * pow(t, k, P)) % P for a, b, k in zip(v, v[33:], W)]
        J = jac(c, pt)
        D = int(J.det())
        if not D:
            continue
        A = J.inv() * D
        direction = [0, 0] + [int(A[3, i]) for i in range(31)]
        # Degree at most five for every partial along this direction.
        # Use the one-sided interpolation derivative on 0,...,5.
        delta = J * (-137)
        for step, co in enumerate([300, -300, 200, -75, 12], 1):
            delta += co * jac(c, [(x + step * y) % P for x, y in zip(pt, direction)])
        da = delta * A
        Z = sum(int(da[i, i]) for i in range(31)) * pow(60, -1, P) % P
        ts.append(t)
        ds.append(D)
        zs.append(Z)
    D, Z = interpolate(ts, ds), interpolate(ts, zs)
    F = [a * X(0) + b * X(k) for a, b, k in zip(v, v[33:], W)]
    guard = (
        F[28] ** 2
        if c == "A"
        else (F[2] - F[0] * F[7] - F[1] * F[6] + 2 * F[6] * F[7] if c == "C" else X(0))
    )
    assert D.degree() == d and Z.degree() == r
    assert D.leading_coefficient() == jac(c, v[33:]).det()
    assert not D % guard and not Z % guard
    assert (D // guard).gcd(Z // guard).is_one()
    print(
        c,
        "weighted curve determinant, probe, gcd degrees",
        d,
        r,
        D.gcd(Z).degree(),
        flush=True,
    )


def boundary(c):
    vals = rnd(33, 879)
    u, v, _, _, _, _, d, e = vals[:8]
    vals[2] = (u * e + v * d - 2 * d * e) % P
    _, partials, _ = weak(c, vals)
    dz = [e, d, 0, 0, 0, 0, v - 2 * e, u - 2 * d] + [0] * 25
    bound = [
        f + partials[2] * k for i, (f, k) in enumerate(zip(partials, dz)) if i != 2
    ]
    j = 2 if c == "C" else 0
    minor = int(matrix(bound[:j] + bound[j + 1 :]).det())
    assert minor
    print(c, "on h=0 after eliminating z, omitted index", j, "minor", minor)


def actual(c, w):
    x = [X(i) for i in range(9)]
    u, v, z, h4, h2, h1, d, e = w[:8]
    H = x[8] + u * x[6] + v * x[5] + z * x[3] + h4 * x[4] + h2 * x[2] + h1 * x[1]
    L = x[4] + d * x[2] + e * x[1]
    T = H * L
    E = [x[i] for i in (4, 2, 1, 0)]
    K = [H] + E
    V = [T] + K

    def lin(i, regs):
        return sum(a * b for a, b in zip(w[i:], regs))

    R = lin(8, V)
    J = T + lin(15, K[:-1])
    if c == "A":
        M = J * (x[4] + lin(19, E[1:3])) + lin(21, V) + w[14] * H * x[1]
        N = lin(27, V[:-1])
        return M * M - N * N + R
    if c == "B":
        M = J * (H + lin(19, E[:-1])) + lin(22, V[:-1]) + w[14] * H * x[1]
        N = T + lin(27, K)
    if c == "C":
        M = J * (T + lin(19, K[:-1])) + lin(23, V[:-1]) + w[14] * H * x[1]
        N = H + lin(28, E)
    return M * N + R


def check_actual(c):
    w = rnd(32, 615)
    w[14] = 0
    parts = []
    for j in range(32):

        def ev(k, j=j):
            return actual(c, w[:j] + [(w[j] + k) % P] + w[j + 1 :])

        # The raw polynomial has total degree at most six.
        partial = sum(
            (ev(k) - ev(0)) * (((-1) ** (k - 1) * comb(6, k) * pow(k, -1, P)) % P)
            for k in range(1, 7)
        )
        assert partial.degree() < 31
        parts.append(partial)
    dets = [int(matrix(parts[:j] + parts[j + 1 :]).det()) for j in (14, 0)]
    assert all(dets)
    print(c, "true and corrected fixed-u determinants", *dets)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print("prime", P)
    for c in "ABC":
        boundary(c)
        check_actual(c)
        probe(c)
    print("PASS")
