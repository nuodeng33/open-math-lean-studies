"""Integer specialization of the two-position divisor on a marked pencil."""

import sympy as sp

t, s = sp.symbols("t s")


def probe():
    U, V, W = 2, 3, 5
    n = [2, 3, 1, 4]
    r = [1, 4, 2, 1]
    k = [7, 5, 9, 4, 7, 2]
    l = [3, 2, 1, 6, 7, -1]

    def C(z):
        a, b, c, d = z
        return [
            a * a,
            2 * a * c,
            2 * a * d,
            2 * b * c - U * b * b,
            2 * b * d - V * b * b,
            2 * c * d - W * b * b,
        ]

    p, a, b, c, d, e = [
        x + (z + s * w) * t + y * t**2 for x, z, w, y in zip(C(n), k, l, C(r))
    ]
    D = V * a - U * b
    N = V * c - U * d
    T = b * c - a * d
    f = sp.cancel((p * N * N - D * T) / t)
    g = sp.cancel(((2 * p * e - a * b) * D + 2 * W * p * T) / t)
    I = sp.resultant(p, D, t)
    J = sp.resultant(D, N, t)
    R = sp.resultant(f, g, t)
    H = sp.cancel(R / (I * J**2))
    assert (sp.degree(f, t), sp.degree(g, t), sp.degree(R, s)) == (4, 4, 16)
    assert I == -4 * (380 * s**2 + 1761 * s + 1212)
    assert J == sp.expand(-160 * (2 * s - 15) * (12 * s + 65))
    assert sp.Poly(H, s, domain=sp.QQ).degree() == 10
    assert sp.degree(sp.gcd(H, H.diff(s)), s) == 0
    assert sp.degree(sp.gcd(H, I * J), s) == 0
    print("degrees q1, q2, resultant, residual", 4, 4, 16, 10)
    print("p and Delta", sp.factor(I))
    print("Delta and N", sp.factor(J))
    print("ten times the residual", sp.Poly(10 * H, s).all_coeffs())
    print("squarefree and coprime to both extraneous factors")
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    probe()
