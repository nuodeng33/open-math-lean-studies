"""Exact horizontal switches, histories 54 to 48 and 48 to 47 at degree 56.

python-flint. All polynomial identities and differentials are over the integers.
"""

from random import Random

from flint import fmpz_mat as Z
from flint import fmpz_mpoly_ctx
from flint import fmpz_poly as P

if not __debug__:
    raise RuntimeError("enable assertions")

X = P([0, 1])


def prefixes54():
    ring = fmpz_mpoly_ctx.get(("x", "q", "t", "b", "a", "d", "v", "u", "g"))
    _x, q, t, _b, a, d, v, _u, _g = ring.gens()
    # s=lambda+1/q, R=d-2ts.
    s = a + 6 * t * t
    R = d - 2 * t * s
    D = 5 * t + q * R
    # q e = q(v+2tm) - D lambda, m=3td_oct - lambda/q
    Eq = q * q * v + 2 * t * (3 * t * q * D - (q * s - 1)) - D * (q * s - 1)
    assert Eq == 7 * t + q * (d - 9 * t * a - 24 * t**3) + q * q * (v - a * R)
    # Section 3 also follows from the octic identities in joint_plane_56.py.
    print("Cubic equation for the octic lift verified.")


def rank47(x, c, d, b, t, alpha, beta):
    Q = x**4 + t * x**3
    C = x**8 + 2 * t * x**7 + c * x**6 + d * x**5 + b * x**3
    # Reduced rows 6,5,3 of shifts Q, X^2, X in input one
    # before the product by Q+alpha X^2+beta X.
    mat = [
        [t**2 - c + alpha, -d + t * alpha + beta, -b - t**2 * beta],
        [1, t, beta - t * alpha],
        [0, 1, alpha - t**2],
    ]

    def span(poly):
        return poly.degrees()[0]

    for sh, row in zip([Q, x**2, x], mat):
        delta = sh * (Q + alpha * x**2 + beta * x)
        if sh == Q:
            delta -= C
        delta -= sum(coeff * x**i for i, coeff in zip([6, 5, 3], row))
        if sh == Q:
            delta -= t * beta * Q
        elif sh == x**2:
            delta -= alpha * Q
        else:
            delta -= t * Q
        assert span(delta) <= 2
    return (
        mat[0][0] * (t * (alpha - t**2) - mat[1][2])
        - mat[0][1] * (alpha - t**2)
        + mat[0][2]
    )


def prefix48(z, x, up):
    q, c, d, a, u, j, l, m, n, g, tau = z[:11]
    b = z[49]
    t = q * tau
    Q = x**4 + t * x**3
    C = x**8 + 2 * t * x**7 + c * x**6 + d * x**5 + b * x**3
    w = x**2 - 3 * t * x
    h = -7 * tau
    k = -j * h
    mu = j + g
    pH = a + j * g
    pC = a * g + l - a * c
    f = l * g + m - pH * a - pC * c
    r = u * g + l * h + n - a * b - pC * d
    v = m * h + n * g - pH * u - pC * b
    if up:
        s0 = u - d * a - 2 * tau * a
        s1 = mu * s0 - 2 * tau * (c - mu) * a - r
        S = s0 + q * s1
        H = C * w + q * C * Q + q * q * k * C * x + a * x**6 + q * S * x**5 + u * x**3
        T = (
            C
            * (
                Q * w
                + mu * Q
                + (q * k + h) * x**3
                + (9 * q * tau**2 - 3 * q * q * tau * k) * x**2
                + (q * mu * k - k) * x
            )
            + (S - 5 * tau * a) * x**7
            + f * x**6
            + (r + mu * q * s1 - 2 * q * tau * f - 6 * q * q * tau * tau * S) * x**5
            + v * x**3
        )
    else:
        H = C * w + a * x**6 - 2 * t * a * x**5 + u * x**3
        T = (
            (H + j * C + l * Q + m * x**2 + n * x) * (Q + g * x**2 + h * x)
            - pH * H
            - pC * C
            - (u * h + m * g) * Q
            - n * h * x**2
        )
    return Q, C, H, T


def prefixes48():
    ring = fmpz_mpoly_ctx.get(
        (
            "x",
            "q",
            "c",
            "d",
            "a",
            "u",
            "j",
            "l",
            "m",
            "n",
            "g",
            "tau",
            "b",
            "alpha",
            "beta",
        )
    )
    x, q, c, d, a, u, j, l, m, n, g, tau, b, alpha, beta = ring.gens()
    z = [q, c, d, a, u, j, l, m, n, g, tau] + [0] * 38 + [b]
    Q, C, H, T = prefix48(z, x, True)
    z[0] = q * 0
    assert prefix48(z, x, True) == prefix48(z, x, False)
    t = q * tau
    k = 7 * j * tau
    # q times the determinant for alpha=1/q, beta=q*k-3*tau
    det = rank47(x, c, d, b, t, alpha, beta)
    iv = alpha
    # substitute alpha without a denominator after multiplication by q.
    coeff = 0 * iv
    for mon, v in det.to_dict().items():
        term = ring.constant(v)
        for i, e in enumerate(mon):
            if i == 13:
                continue
            term *= ((q * k - 3 * tau) if i == 14 else ring.gen(i)) ** e
        if mon[13] == 2:
            assert not (term % q)
            term = term // q
        else:
            term *= q ** (1 - mon[13])
        coeff += term
    assert not ((coeff - d - 7 * tau) % q)
    w = x * x - 3 * t * x
    mu = j + g
    f = l * g + m - (a + j * g) * a - (a * g + l - a * c) * c
    r = u * g - 7 * tau * l + n - a * b - (a * g + l - a * c) * d
    s0 = u - d * a - 2 * tau * a
    s1 = mu * s0 - 2 * tau * (c - mu) * a - r
    S = s0 + q * s1
    chi = a + (c - mu) * a * q + q * q * f + 3 * q**3 * tau * S
    raw = (q * H + (1 - mu * q) * C + chi * Q) * w + (q * mu - 1) * H
    diff = raw - q * a * C - q * q * T
    assert diff.degrees()[0] <= 4
    print("Two paths agree at zero, shifted 12 and 14 reconstructed.")


def chart(z, case):
    def row(i, basis):
        return sum(z[i + k] * v for k, v in enumerate(basis))

    if case == 54:
        t, b = z[0], z[49]
        Q = X**4 + t * X**3
        C = X**6 - 2 * t * X**5 + b * X**3 + z[51] * (X**8 + b * X**5)
        H = X**10 - t * X**9 + row(1, [X**8, X**7, X**5, X**3])
        T = (H + row(5, [C, Q, X**2, X])) * (Q + row(9, [X**2, X]))
    else:
        Q, C, H, T = prefix48(z, X, case == 47)
    U = [C, Q, X**2, X]
    V = [H, *U]
    M = T + row(11, V)
    R = H + row(16, U)
    N = row(20, V)
    K = row(25, V)
    P = M**2 - N**2 + z[30] * (R**2 - K**2)
    J = M * R - N * K
    W = [J, T, *V, X**0]
    F = P + row(31, W)
    G = P + row(39, W[:-1])
    return F * G + row(46, [J, T, H]) + z[50] * C


def check():
    rng = Random(1)
    raw = [rng.randint(-4, 4) for _ in range(51)] + [0]
    raw[0] = 0
    raw[30] = 1
    z = [P([w]) for w in raw]
    c, d, *_unused, g, tau = raw[1:11]
    b = raw[49]
    h = -7 * tau
    assert b - d and 2 * b - d and tau and d - h and c * h + g * d - 2 * g * h - b

    def der(k, case):
        v = z.copy()
        v[k] += X**64
        y = chart(v, case)
        assert y[56] == 1 and not y[55] and not y[120] and not y[119]
        return [int(y[64 + i]) for i in range(3, 55)]

    for case in [54, 48]:
        cols = [der(k, case) for k in range(1, 51)]
        if case == 54:
            diff = der(51, 54)
        else:
            assert chart(z, 47) == chart(z, 48)
            diff = [s - t for s, t in zip(der(0, 47), der(0, 48))]
        high = Z([w[2:] for w in cols]).det()
        cross = Z([w[:1] + w[2:] for w in cols + [diff]]).det()
        print(case, "high determinant", high)
        print(case, "cross determinant", cross)
        assert high and cross


if __name__ == "__main__":
    prefixes54()
    prefixes48()
    check()
    print("PASS")
