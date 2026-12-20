"""Exact rank relations at zero pivots of the finite positive-K model."""

from radial_six import upstream

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")


def verify():
    upstream()
    import a_shift_high as sh

    K, u, w, l, g, b, a = sh.ctx.gens()[:7]
    D, Z, L, p, q, T = sh.D, sh.Z, sh.L, sh.p, sh.q, sh.T
    S, R = sh.S, sh.R
    m = L - q * u - p * w
    z = L + b * u + a * w
    F = sh.minus(sh.times(K, D), sh.times(l, Z))
    F[6] += u
    F[5] += w
    F[3] += z
    J, rem = sh.div(sh.mul(F, F), S)
    Q = [sh.zero] * 5
    Q[4] = g
    for i, j in ((2, a), (1, b)):
        Q[i] = (
            j * g + K**3 * (S[12 + i] - 4 * j) / 8 - rem[12 + i] / 2 - K * R[12 + i] / 2
        )
    d = sh.times(sh.one / 2, J)
    d[0] += g - K**3 / 8
    h = sh.plus(sh.times(K, F), Q)
    r = sh.plus(
        sh.minus(
            sh.minus(sh.times(K**3, R), sh.times(2 * K * K, sh.mul(S, d))),
            sh.times(K, sh.mul(d, d)),
        ),
        sh.mul(h, h),
    )
    pi = [r[i] - D[i] * r[12] for i in range(12)]
    A, B, C = [
        K * (pi[i] - Z[i] * pi[8]) - f * r[12] for i, f in [(6, u), (5, w), (3, z)]
    ]
    P = K * pi[8] + l * r[12]
    U = C - (q + b) * A - (p + a) * B
    E = sh.ee
    assert [E[0], E[1], E[2], E[3] + 2 * b * E[1] + 2 * a * E[2]] == [
        r[11] // K**2,
        pi[10] // K,
        pi[9] // K,
        pi[7] // K,
    ]
    assert K * E[4] == 2 * w * A - m * P
    assert K * E[5] == 2 * (u * B - w * A)
    assert K * E[6] == 2 * (u * U - m * A) + (p + a) * K * E[5]
    assert K * sh.twin == 2 * (w * U - m * B) - (q + b) * K * E[5]
    # The first pair of equations and last 3-by-2 rank relation suffice.
    assert m.derivative(34) == -sh.one / 2
    rows = [*E[:4], P, A, B, U]
    pivots = [11, 10, 9, 7, 8, 6, 5, 3]
    for i, (row, idx) in enumerate(zip(rows, pivots)):
        assert row.derivative(idx + 19) == K ** [1, 2, 2, 2, 4, 4, 4, 4][i]
        assert not any(row.derivative(j + 19) for j in pivots[i + 1 :])
    guards = [2 * u * w * T + m * L, 2 * u * w * T + 2 * m * (q * u + p * w) + 3 * m**2]
    assert [f.derivative(34).derivative(34) for f in guards] == [
        sh.one / 2,
        3 * sh.one / 2,
    ]
    print(
        "Rank equations, both complementary rows, eight pivots and the two gate numerators checked."
    )


if __name__ == "__main__":
    verify()
