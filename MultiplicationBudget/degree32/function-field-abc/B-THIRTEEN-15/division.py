"""Exact remainder test for the singular C(0)=1 B13 center."""

import sympy as S

if not __debug__:
    raise RuntimeError("Enable assertions")

z, v, p, q = S.symbols("z v p q")
u1, u2, u3, u4, u5 = S.symbols("u1 u2 u3 u4 u5")
L = S.symbols("L0:15")
T = z**6 + u5 * z**5 + u4 * z**4 + u3 * z**3 + u2 * z**2 + u1 * z
Y = z**16 + sum(y * z**i for i, y in enumerate(L))


def div(P, Q):
    return S.div(P, Q, z)


def co(P, i):
    return S.expand(P).coeff(z, i)


def residual(P, T):
    C = div(P, T**2)[0]
    A = co(C, 3)
    assert S.expand(A + 2 * co(T, 5)) == 0
    Q, R = div(P, T + q)
    assert S.expand(Q - div(P, T)[0] + q * C) == 0
    f, g = co(R, 5), S.expand(co(R, 3) - A * co(R, 4))
    assert S.degree(f, q) <= 1 and S.degree(g, q) <= 1
    return C, f, g


def check():
    C, _, _ = residual(Y, T)
    # Affine dependence on the constant of a centered polynomial in any even degree.
    for j in range(1, 5):
        assert not co(C, j).has(*[u1, u2, u3, u4, u5][: j + 1])
    D = z**4 + 2 * v * z**3 + (3 * v**2 + 4 * p) * z**2 + (4 * v**3 + 20 * p * v) * z
    T0 = z**6 - v * z**5 - 2 * p * D
    C0, f, g = residual(z**16, T0)
    assert S.expand(C0 - co(C0, 0) - D) == 0
    assert S.expand(f.coeff(q) + 2 * v * (112 * p**2 + 70 * p * v**2 + 3 * v**4)) == 0
    assert (
        S.expand(
            g.coeff(q) + v * (576 * p**3 - 56 * p**2 * v**2 - 92 * p * v**4 - v**6)
        )
        == 0
    )
    assert S.expand(f.subs(p, 0) - v**11 + 6 * q * v**5) == 0
    assert S.expand(g.subs(p, 0) - q * v**7) == 0
    res = S.resultant(f.coeff(q).subs(v, 1), g.coeff(q).subs(v, 1), p)
    assert res == 2706423808
    print("q slopes", S.factor(f.coeff(q)), S.factor(g.coeff(q)))
    print("resultant", res)
    print("Centered quotient and linear remainder identities verified.")


if __name__ == "__main__":
    check()
