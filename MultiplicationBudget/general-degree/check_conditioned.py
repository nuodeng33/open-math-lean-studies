"""Round trips for the affine prefix and high-coefficient recursions."""

from conditioned_tail import (
    A_step,
    B_step,
    C_step,
    F,
    at,
    monic_target,
    positive_gap,
    res,
    univar,
    x,
)


def sample(d, letter, seed=1):
    def nextc():
        nonlocal seed
        seed = seed * 48271 % 2147483647
        return F(seed % 19 - 9)

    def gap():
        return sum(x**j * nextc() for j in positive_gap(d))

    H = x ** (2 * d) + sum(x**j * nextc() for j in range(2 * d - 2, 0, -1))
    L = x**d + sum(x**j * nextc() for j in range(d - 2, 0, -1))
    T = H * L
    prefix = [at(H, j) for j in range(2 * d - 2, d - 1, -1)] + [
        at(L if letter == "A" else H, j) for j in range(d - 2, 0, -1)
    ]
    phi, rho = nextc(), nextc()
    rest = T * phi + H * rho + gap() + nextc()
    if letter == "A":
        e = x**d + sum(x**j * nextc() for j in range(d - 2, 0, -1))
        omega, gamma = nextc(), nextc()
        V = sum(x**j * nextc() for j in positive_gap(2 * d))
        mean = H * (L + omega) * (e + gamma) + V + nextc()
        q = F(3)
        dif = T * q + H * nextc() + gap()
        Y = (mean + dif) * (mean - dif) + rest
        scalar = q**2
    else:
        R = H + gap()
        P = T + H * nextc() + gap()
        q = F(-3)
        Z = H * q + gap()
        xi, lam, gamma = nextc(), nextc(), nextc()
        left, right = P + Z, P - Z
        w = gap()
        if letter == "B":
            # Two successive products in the original one-use order.
            # The constants supply gamma RP + xi RZ, with the
            # remaining terms in the old space absorbed in rest.
            a, b = (gamma + xi) / 2, (gamma - xi) / 2
            first = (R + lam) * right
            Y = (left + b) * (first + R * a + w) + rest - b * (lam * right + R * a + w)
            scalar = q
        else:
            first = left * right
            Y = (
                (R + lam) * (first + P * gamma + H * xi + w)
                + rest
                - (P * gamma + H * xi + w) * lam
            )
            scalar = gamma / 2 + at(P - T, 2 * d) * lam
    return Y, prefix, H, L, scalar


def run(d, letter, seed=1):
    Y, P, H, L, s = sample(d, letter, seed)
    fn = {"A": A_step, "B": B_step, "C": C_step}[letter]
    v = fn(Y, P)
    assert v.data["H"] == H and v.data["L"] == L
    assert len(v.residual) == 2 * d - 3
    assert univar(v.equation.numer).eval(s.as_expr()) == 0
    exact, ok = v.polynomials()
    assert ok.degree() == 1 and ok.eval(s.as_expr()) == 0
    pivot = {"A": 3 * d - 3, "B": 3 * d - 2, "C": 4 * d - 3}[letter]
    test = v.head()
    assert test.degree() == 1 and pivot == max(v.residual)
    if d == 4:
        # Move every coefficient below the stated high cutoff.
        cutoff = 4 * d - 3 if letter == "C" else 3 * d - 3
        YY = Y + sum(x**i * (5 + i * i) for i in range(cutoff))
        moved = fn(YY, P)
        assert moved.head() == test
        assert moved.counts()[1] == 0
        # The original input normalization is invertible.
        a = sum((x + 3) ** i * at(Y, i) * 7 for i in range(33))
        assert monic_target([at(a, i) for i in range(33)]) == (Y, F(7), F(-3))
    print(
        d,
        letter,
        "degree",
        exact.degree(),
        "first gcd",
        test.degree(),
        "scalar",
        s,
        "roots",
        v.counts(),
    )
    if letter == "A":
        e = v.data["e"]
        h = res(H, L)
        j = res(H * L, e**2)
        assert F(exact.degree()) == 3
        assert (
            univar(v.equation.numer).LC() / univar(v.equation.denom).LC()
            == -j.as_expr()
        )
        assert h and j


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for d in range(4, 9):
        for c in "ABC":
            run(d, c)
