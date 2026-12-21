"""Exact identities used by the two-root real construction, with SymPy."""

from sympy import oo

from conditioned_tail import F, at, one, pos, res, u, univar, x


def targets(d):
    S = x ** (4 * d) + sum(
        x**i * ((13 * i + 11 * i * i + 17) % 23 - 11) for i in range(4 * d - 1)
    )
    R = sum(x**i * ((7 * i * i + 5 * i + 6) % 31 - 15) for i in range(4 * d))
    return S, R


def check(d):
    S, R = targets(d)
    Y = S * S + R
    tau = at(R, 4 * d - 1)
    assert tau
    L = x**d + sum(x**i * (i + 1) for i in range(1, d - 1))
    h, B, C = (res(S, L**i) for i in (3, 2, 1))
    r1, r2 = res(R * L, S), res(R * L**2, S)
    omega = F(3)
    s = B / h
    J = (L + omega) * (L + s - omega)
    H = pos(S // J)
    assert res(S, J) == 0 and res(H, L) == h
    T = H * L
    G = H * J
    K = u
    mu = (res(Y, G) + K * res(T**2, G)) / h
    assert mu == tau / h - s * K
    delta = -mu / (2 * K)
    M = G + pos((Y - G**2 + T**2 * K - H * T * mu) // G) / 2
    assert M == pos(S) + (H * K - pos(H // L) * (tau / h)) / 2
    B0 = Y - M**2 + (T + H * delta) ** 2 * K
    Gamma = h * r2 + B * r1 + tau * C
    Q = (
        -(h**2) * K**3
        + (B**2 - 4 * h * C) * K**2
        + (4 * h * r1 + 2 * B * tau) * K
        + tau**2
    )
    assert res(B0, H) * h == Gamma
    assert res(B0, T) * 4 * K * h == Q
    assert res(B0, T) * 4 * K * h == (B * K + tau) ** 2 - h * K * (
        h * K * K + 4 * C * K - 4 * r1
    )
    assert univar(Q.numer).count_roots(0, oo) > 0
    print(
        "diagonal",
        d,
        "h",
        h,
        "Gamma",
        Gamma,
        "positive scale roots",
        univar(Q.numer).count_roots(0, oo),
    )


def elimination(d):
    S, R = targets(d)
    beta = at(S, 4 * d - 3)
    tau = at(R, 4 * d - 1)

    def gamma(L):
        return (
            res(S, L**3) * res(R * L**2, S)
            + res(S, L**2) * res(R * L, S)
            + tau * res(S, L)
        )

    if d == 4:
        L = x**d + x**2 * u + x * (beta / 4)
        g = gamma(L)
        assert g.numer.degree() == 5
        assert (
            g.numer.LC / g.denom.LC
            == (tau * beta / 2).numer.LC / (tau * beta / 2).denom.LC
        )
        assert not (res(S, L**3)).numer.degree()
    elif d == 5:
        for v in (F(0), one / 3):
            L = x**d + x**3 * u + x**2 * (beta / 4) + x * (v * u**2)
            g = gamma(L)
            a = tau * (1 - 7 * v + 15 * v**2 - 10 * v**3 + v**4)
            assert g.numer.degree() == 8
            assert g.numer.LC / g.denom.LC == a.numer.LC / a.denom.LC
    else:
        L = x**d + x ** (d - 3) * (beta / 4) + x * u
        g = gamma(L)
        assert g.numer.degree() <= 3
        S += x ** (4 * d - 4)
        g1 = gamma(L)
        assert g1.numer.degree() <= 3 and (g1 - g + tau * u**3).numer.degree() < 3
    print("residue curve", d, "degree", g.numer.degree())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for d in (4, 5, 6, 7, 8, 11, 12):
        check(d)
        elimination(d)
