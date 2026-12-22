"""Removal of the bounded-prefix residue condition at degree 44."""

import numpy as np

from wall_fields44 import Jet, hal, interp, matrix, p, powers, qua, rows


def lin(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def q(z, u, v, h):
    r, s, x, y = z
    return [
        r * r,
        2 * r * x,
        2 * r * y,
        2 * s * x - u * s * s,
        2 * s * y - v * s * s,
        2 * x * y - h * s * s,
    ]


def evaluate(raw, kind):
    n = len(raw)
    z = [
        Jet(int(a), v[:, None])
        for a, v in zip(raw, np.eye(n, dtype=np.int64), strict=True)
    ]
    l, m, u, v, h, c, al, be, r, x, y, a, b, A, B = z[:15]
    M, N = z[15:21], z[21:27]
    ell = A
    if kind in ("H1", "H2", "H3"):
        A = -ell * B
        Bi = B.inv()
    if kind == "H3":
        eps = h
        s = z[41]
        zr = z[42:46]
        t, D, Z = z[46:49]
        w = eps * eps * Z
        delta = eps * w
        h = -eps * (B + delta * A)
    if kind == "H4":
        zeta = B
        eta = b
        B = h * zeta
        b = (v * a - h * eta) * u.inv()
    X, S, Q = map(Jet, powers[[1, 2, 4]])
    L = Q + l * S + m * X
    H = L * L + u * L * S + v * L * X + h * S * X + c * L + al * S + be * X
    T = H * L
    basis = [H * H, H * S, H * X, L * S, L * X, S * X]
    old = [T, H, L, S, X, 1]
    F = (
        T * (T + r * H + x * S + y * X)
        + A * (H * S * X)
        + lin(M, basis)
        + lin(z[27:33], old)
    )
    G = T * (H + a * S + b * X) + B * (H * S * X) + lin(N, basis) + lin(z[33:39], old)
    Y = F * G + lin(z[39:41], old[:2])

    def finite(s, zr):
        t = ell - h * s * Bi
        center = q([r + t, s, x + t * a + u * s, y + t * b + v * s], u, v, h)
        correction = [-1, al, be, 0, 0, 0]
        val = q(zr, u, v, h)
        return [
            center[i] - 4 * (M[i] + t * N[i] + s * correction[i]) - val[i]
            for i in range(6)
        ]

    if kind in ("H1", "H2"):
        eq = finite(z[41], z[43:47]) + finite(z[42], z[47:51])
    elif kind == "H3":
        eq = finite(s, zr)
        U = u + eps * (a + delta * x)
        V = v + eps * (b + delta * y)
        r0 = 1 + delta * r
        z0 = [a0 + delta * b0 for a0, b0 in zip(N, M, strict=True)]
        I = (r0 + w * t).inv()
        C = -(U * t + 2 * eps * (al + eps * z0[1])) * I
        E = -(V * t + 2 * eps * (be + eps * z0[2])) * I
        eq.extend(
            [
                t * (2 * r0 + w * t) - 4 * (1 - eps * z0[0]),
                2 * (a + delta * x) * D
                - u * D * D
                + 2 * (1 + eps * D) * Z * C
                + 4 * Z * eps * eps * eps * z0[3],
                2 * (b + delta * y) * D
                - v * D * D
                + 2 * (1 + eps * D) * Z * E
                + 4 * Z * eps * eps * eps * z0[4],
                2 * Z * (U * E + V * C + w * C * E)
                + (B + delta * A) * D * (2 + eps * D)
                + 4 * Z * eps * eps * eps * z0[5],
            ]
        )
    elif kind == "H4":
        eq = []
        for i in range(2):
            s, t, Z = z[41 + i], z[43 + i], z[45 + i]
            D = -(zeta + s) * A.inv()
            delta = h * D
            z0 = [a0 + delta * b0 for a0, b0 in zip(N, M, strict=True)]
            r0 = 1 + delta * r
            U = u * s + a + delta * x
            V = v * s + b + delta * y
            I = (r0 + delta * t).inv()
            C = -(U * t + 2 * (al * s + z0[1])) * I
            E = -(V * t + 2 * (be * s + z0[2])) * I
            k = 2 * a * u.inv() + h * Z
            eq.extend(
                [
                    t * (2 * r0 + delta * t) - 4 * (s - z0[0]),
                    -u * k * Z + 2 * D * (k * x + (s + k) * C + 2 * z0[3]),
                    -v * k * Z
                    - 2 * k * eta * u.inv()
                    + 2 * D * (k * y + (s + k) * E + 2 * z0[4]),
                    -k * (2 * s + k)
                    + 2 * D * (U * E + V * C + delta * C * E + 2 * z0[5]),
                ]
            )
    else:
        raise ValueError
    out = Y.v @ interp % p
    J = Y.d @ interp % p
    f = [int(a.v) for a in eq]
    assert not any(f), f
    return out[rows], np.concatenate(
        [J[:, rows], np.concatenate([a.d for a in eq], axis=1)], axis=1
    )


def inv(x):
    if not int(x) % p:
        raise ZeroDivisionError
    return pow(int(x), -1, p)


def solve(z, kind):
    _l, _m, u, v, h, _c, al, be, r, x, y, a, b, ell, B = z[:15]
    h = 0
    z[4] = 0
    N = z[21:27]
    if kind in ("H1", "H2", "H3"):
        if not (u * v * B) % p:
            raise ZeroDivisionError
        s1, s2 = z[41:43]
        Z1, Z2 = z[43:47], z[47:51]
        if kind == "H1":
            a1, t1, c1, d1 = Z1
            a2, t2, c2, _d2 = Z2
            Z2[3] = (v * t2 + (c1 - u * t1) * (d1 - v * t1) * inv(c2 - u * t2)) % p
            s2 = (s1 - (a1 * a1 - a2 * a2) * qua) % p
            z[47:51] = Z2
            z[42] = s2
            q1, q2 = q(Z1, u, v, h), q(Z2, u, v, h)
            W = [
                ((q1[i] - q2[i]) * inv(s1 - s2) - (s1 + s2) * Q) % p
                for i, Q in enumerate(q([0, 1, u, v], u, v, h))
            ]
            al = z[6] = ((2 * (r + ell) * u - W[1]) * qua) % p
            be = z[7] = ((2 * (r + ell) * v - W[2]) * qua) % p
            x = z[9] = (W[3] * hal - ell * a) % p
            y = z[10] = (W[4] * hal - ell * b) % p
        if kind == "H2":
            if not Z1[0] * ((Z1[1] - Z2[1]) % p) * ((Z1[1] + Z2[1]) % p):
                raise ZeroDivisionError
            s2 = z[42] = s1
            t1, t2 = Z1[1], Z2[1]
            Z2[0] = Z1[0]
            Z1[2:] = Z2[2:] = [u * (t1 + t2) * hal % p, v * (t1 + t2) * hal % p]
            z[43:51] = [*Z1, *Z2]
        if kind == "H3":
            k = a * inv(u) % p
            b = z[12] = v * k % p
            D = (2 * k - B * inv(u * v)) % p
            Z = B * D * inv(4 * u * v) % p
            if not Z:
                raise ZeroDivisionError
            z[42:49] = [*Z1, 2, D, Z]
            z = z[:49]
        c0 = q([r + ell, s1, x + ell * a + u * s1, y + ell * b + v * s1], u, v, 0)
        g0 = q(Z1, u, v, h)
        z[15:21] = [
            ((aa - bb) * qua - ell * n - s1 * i) % p
            for aa, bb, n, i in zip(c0, g0, N, [-1, al, be, 0, 0, 0], strict=True)
        ]
    elif kind == "H4":
        z = z[:47]
        eta, zeta = b, B
        A = ell
        k = a * inv(u) % p
        b = v * k % p
        s1, s2 = z[41:43]
        B = 0
        c0 = 2 * k % p

        # row pairs impose sums and differences of the second and third old classes.
        def row(s):
            D = -(zeta + s) * inv(A) % p
            U = u * (s + k) % p
            V = v * (s + k) % p
            t = 2 * (s - N[0]) % p
            C = -(U * t + 2 * al * s) % p
            E = -(V * t + 2 * be * s) % p
            sum_target = (c0 * (s + k) * inv(D) - U * E - V * C) % p
            dif_target = (
                -c0 * eta * inv(D) - c0 * (v * x - u * y) - (s + c0) * (v * C - u * E)
            ) % p
            return sum_target * hal % p, dif_target * hal % p

        r1, r2 = row(s1), row(s2)
        plus = (r1[0] - r2[0]) * inv(s2 - s1) % p
        minus = (r1[1] - r2[1]) * inv(s2 - s1) % p
        N[1] = (plus + minus) * inv(2 * v) % p
        N[2] = (plus - minus) * inv(2 * u) % p
        N[5] = (r1[0] + (s1 + k) * plus) % p
        N[4] = (v * N[3] - r1[1] - (s1 + c0) * minus) * inv(u) % p
        z[21:27] = N
        for i, s in enumerate([s1, s2]):
            D = -(zeta + s) * inv(A) % p
            t = z[43 + i] = 2 * (s - N[0]) % p
            C = -(u * (s + k) * t + 2 * (al * s + N[1])) % p
            z[45 + i] = 2 * D * (c0 * x + (s + c0) * C + 2 * N[3]) * inv(u * c0) % p
    return z


def samples(kind):
    state = 3107
    while True:
        raw = []
        for i in range(51):
            state = state * 48271 % 2147483647
            raw.append(state % p)
        try:
            z = solve(raw, kind)
            y, J = evaluate(z, kind)
        except ZeroDivisionError:
            continue
        yield z, y, J


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for kind in ("H1", "H2", "H3", "H4"):
        it = samples(kind)
        for i in range(3):
            z, y, J = next(it)
            m = matrix(J)
            assert m.rank() == len(z) and m.det()
            print(kind, i, "rank", m.rank(), "determinant", int(m.det()))
