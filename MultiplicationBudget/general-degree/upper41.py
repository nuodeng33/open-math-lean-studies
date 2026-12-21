"""Truncated two-parameter recovery for history 41, modulo 1009."""

from fifth_upper import P, lin, mul, plus, scale, setup
from full_endings import gain, powers, projection_rank, radical, times

if not __debug__:
    raise RuntimeError("enable assertions")


def test():
    H, T, V, A0, G, _basis, r = setup()
    U = V[:-1]
    alpha, beta = r[:2]
    assert alpha != beta and (alpha + beta) % P != 0
    A = plus(A0, scale(alpha, G))
    B = plus(A0, scale(beta, G))
    D = plus(H, lin(r[2:6], V[2:]))
    u, v, k, w = lin(r[6:11], U), lin(r[11:17], V), r[17], lin(r[18:23], U)
    J = powers(22) + [mul(T, T), mul(D, H, T), mul(D, T, T)]
    cols = times(plus(mul(D, A), scale(k, G)), V) + times(mul(D, B), U) + times(B, U)
    assert projection_rank(J) == 26 and gain(J, cols) == 12
    directions = radical(J, cols)
    assert len(directions) == 4

    def decode(x):
        return lin(x[:6], V), plus(mul(D, lin(x[6:11], U)), lin(x[11:], U))

    s, t = zip(*(decode(x) for x in directions), strict=True)
    inner = plus(mul(D, plus(A, u)), scale(k, G), w)
    outer = plus(B, v)
    first = [plus(mul(inner, x), mul(outer, y)) for x, y in zip(s, t, strict=True)]
    second = [
        mul(s[i], t[i]) if i == j else plus(mul(s[i], t[j]), mul(s[j], t[i]))
        for i in range(4)
        for j in range(i + 1)
    ]
    old = powers(17) + [A0, G]
    assert (
        projection_rank(old) == 20
        and gain(old, second) == 2
        and gain(old + second, first) == 4
    )
    print("41 cut 18, linear quotient rank 12, kernel dimension 4")
    print("J pivots 8, readout 2, quadratic gain 2, linear gain 4")
    print("PASS")


if __name__ == "__main__":
    test()
