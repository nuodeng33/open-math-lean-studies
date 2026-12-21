"""Exact examples and independent square identities for CUBE-FIRST-44."""

import sympy as sy
from flint import fmpq as Q
from flint import nmod_mat

from check_cube_ends import PRIME, SAMPLE, X, chart, residue
from check_mark_cuts import functions


def det(a, b, c):
    return (
        a[0] * (b[1] * c[2] - b[2] * c[1])
        + a[1] * (b[2] * c[0] - b[0] * c[2])
        + a[2] * (b[0] * c[1] - b[1] * c[0])
    )


def point(values, mode, verify=False):
    pars = list(map(Q, values))
    d, e, U, D, h, H4, H2, H1, a, b, mu, c, P4, P2, P1, P0, t, x = pars[:18]
    r = pars[-1]
    k = (U, D)
    nu = (r * U - a, r * D - b)
    chi = r * h - D * a - U * b
    gamma = r * r * h - 2 * a * b
    L = X**4 + d * X**2 + e * X
    H = (
        X**8
        + (U + 2 * d) * X**6
        + (D + 2 * e) * X**5
        + H4 * X**4
        + (h + U * e + D * d + 2 * d * e) * X**3
        + H2 * X**2
        + H1 * X
    )
    S = H + r * L + nu[0] * X**2 + nu[1] * X + mu
    if mode == "pair":
        # Reuse position 16 for the scale of beta.
        alpha = t
        gap = alpha * gamma / chi
        t = alpha * r - gap
        x = alpha * nu[0]
        pars[16:18] = t, x
    y = -(chi * t + b * x) / a
    v = t * L + x * X**2 + y * X
    P = H * (L + r + c) + P4 * X**4 + P2 * X**2 + P1 * X + P0

    def project(Q0):
        m = Q0 % S
        assert m[7] == 0
        return m[6], m[5], m[3] - e * m[6] - d * m[5]

    def guard(P):
        K = P - S * (L + c)
        assert project(K) == (a, b, r * h)
        assert project(L * v) == (x - t * U, y - t * D, -t * h)
        return det(project(K), project(L * v), project(K * v))

    D0 = guard(P)
    if mode == "infinity":
        slope = guard(P + X**2) - D0
        assert slope == det((a, b, r * h), project(L * v), (t, 0, y)) != 0
        pars[13] -= D0 / slope
        P -= X**2 * D0 / slope
        assert not guard(P)
    if verify:
        assert chi * gamma
        if mode == "infinity":
            assert nu[0] * y != nu[1] * x
        assert k[0] * y != k[1] * x
        if mode == "pair":
            assert alpha * nu[1] == y and gap == alpha**2 and D0
            for position in (-1, 1):
                left = P + alpha * position * L
                right = P + position * S - alpha * position * L
                diff = left * right - P * (P + position * S) - L * v
                rem = diff - diff[12] * H * L
                rem -= rem[8] * H
                assert rem.degree() <= 4 and rem[3] == 0
        print(mode, "v", (t, x, y), "P2", pars[13], "D", guard(P))
    return chart(pars, 1, verify)


def rank_check(mode):
    pars = list(map(Q, SAMPLE))
    if mode == "pair":
        pars[16] = Q(16, 11)
    y = point(pars, mode, True)
    mat = []
    for j in range(24):
        if j == (17 if mode == "pair" else 13):
            continue
        b = pars.copy()
        b[j] += PRIME
        z = point(b, mode)
        mat.append([residue((z[i] - y[i]) / PRIME) for i in range(20, 43)])
    d = int(nmod_mat(mat, PRIME).det())
    assert d
    print("upper derivative determinant mod", PRIME, d)


def symbolic():
    A, B, u, v, h, j, r, x, y, t, alpha = sy.symbols("A B u v h j r x y t alpha")
    # A,B are the two entries of nu.
    line = [
        j**2,
        2 * j**2 * A,
        2 * j**2 * B,
        j**2 * (2 * r * A - u * r**2) - 4 * (x - t * u),
        j**2 * (2 * r * B - v * r**2) - 4 * (y - t * v),
        j**2 * (2 * A * B - h * r**2) + 4 * h * t,
    ]
    p, X0, Y, R1 = functions(line, (u, v, h))
    assert p == j**2
    assert sy.expand(X0 + 8 * j**4 * (A * y - B * x)) == 0
    assert (
        sy.expand(
            Y.subs({x: alpha * A, y: alpha * B})
            - 16 * (A * A + B * B) * j**4 * (alpha**2 - (alpha * r - t) * j * j)
        )
        == 0
    )
    assert sy.expand(R1.subs(j, 0)) == 0
    assert det((1, 1, 4), (4, 8, 12), (-3, 0, 2)) == 68
    print("limiting determinant and the two nonzero positions checked")


if __name__ == "__main__":
    symbolic()
    rank_check("pair")
    rank_check("infinity")
