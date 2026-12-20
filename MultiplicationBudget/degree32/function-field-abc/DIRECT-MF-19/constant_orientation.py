"""Match the two ordered A equations and check orientation factors.
Use Python -B with assertions and the adjacent division and fourteen modules.
"""

import fourteen
import sympy as sp
from constant_fibre import (
    A,
    D,
    G,
    J,
    Jw,
    K,
    L,
    P,
    Z,
    a,
    b,
    g,
    k,
    names,
    one,
    s3,
    solve65,
    substitute,
    u,
    w,
)
from division import B, S, W, cv, e, var


def sign(order):
    return (-1) ** sum(i > j for t, i in enumerate(order) for j in order[t + 1 :])


def check_old():
    pp4 = solve65(cv(e, W, 4) + g)
    pr, kold = fourteen.equations()
    args = (
        [K, -u, -w, L, pp4, b, a]
        + [S[i] for i in range(15)]
        + [var.get("B" + str(i), 0 * one) for i in range(3, 16)]
    )
    args += [0 * one] * (len(fourteen.V) - len(args))
    assert kold.compose(*args) == -k and pp4.derivative(5) == -one
    rows = [s3, A, D, P, Z, 2 * G, -2 * J, -2 * Jw]
    for i, (ff, gg) in enumerate(zip(pr, rows)):
        po = ff.compose(*args) - gg
        for j, d in reversed(list(enumerate([11, 10, 9, 7][: min(i, 4)]))):
            assert rows[j].derivative(names.index("B" + str(d))) == one
            po = substitute(po, **{"B" + str(d): B[d] - rows[j]})
        assert not po
    assert sign((4, 5, 6, 3, 7, 2, 1)) == 1
    print("all eight division rows reduced to FOURTEEN, including orientation")


def check_pivots():
    p, b, l, k, B, H, U, s = sp.symbols("p b l k B H U s")
    d = p * b
    # The 3 by 3 tangent block, and the P7,J,Jw pivots at T=0.
    assert (
        sp.Matrix(
            [[b / 4, p / 4, 2 * B], [d / 32, 0, -p * B / 4], [0, d / 32, -b * B / 4]]
        ).det()
        == 6 * B * (d / 32) ** 2
    )
    # Equivalent sign of G,J after replacing them by J,Jw.
    assert sp.Matrix([[0, 1], [H / U, s / U]]).det() == -H / U
    # Unbalanced axis columns and rows.  Input coordinates a,b,L,u,w,g.
    assert sign((2, 5, 6, 4, 3, 1)) == sign((2, 4, 1, 5, 3, 6)) == 1
    # Resonant: high, low, and change of variables with t=lambda/K=1/L.
    assert sp.Matrix([[-d, 0, -d], [0, -p, 0], [2 * b, -b, 0]]).det() == -2 * d**2
    assert sign((6, 3, 4, 5, 1, 2)) == -1
    assert (
        sp.simplify(
            -4 * b * (-(l**2) / k) * p * (b * l) * l**2 - 4 * p * b**2 * l**5 / k
        )
        == 0
    )
    # Small K at gamma=1. r is already constrained. The last column is h.
    mat = sp.Matrix(
        [
            [-d, -d, 0, d],
            [2 * p, 0, -p, 0],
            [0, 2 * b, -b, 0],
            [-3 * d, -3 * d, d * (1 - H), 2 * d],
        ]
    )
    assert sp.expand(mat.det() - 4 * H * d**3) == 0
    assert sign((5, 6, 4, 1, 2, 3)) == -1
    assert sign((5, 6, 4, 2, 1, 3)) == 1
    print("linear pivots and sign permutations OK")


def sample():
    # u in this test is p, v is beta. Check the real orientations by
    # signed rational intervals independently of the pole calculation.
    p, b = sp.symbols("p b")
    y, m, l, n, P0, Q0, D0, a0 = -1, 3, 2, 4, 5, 7, 9, 11
    d = p * b
    G = 2 * b**3 + y * p**3 / 2 + l * p + n * b + (d - m) * (-(p**2) + P0 * p + Q0 * b)
    H = (d - m) * (
        -(p**3) / 2 - 2 * b**2 + P0 * p**2 - 2 * Q0 * d + m * Q0 - n + D0 * p
    ) - a0 * p
    J = sp.expand(G.diff(p) * H.diff(b) - G.diff(b) * H.diff(p))
    lst = sp.subresultants(G, H, b)
    r = sp.Poly(sp.cancel(lst[-1] / p**2), p)
    t = sp.Poly(lst[-2], b)
    assert t.degree() == 1 and r.degree() == 13

    def signs(r, v):
        nn, dd = sp.fraction(sp.cancel(v))
        q = sp.Poly(nn * dd, p).rem(r)
        rr = r.intervals(eps=sp.Rational(1, 10**20))
        result = []
        for (left, right), n0 in rr:
            assert n0 == 1 and q.eval(left) and q.count_roots(left, right) == 0
            result.append(int(sp.sign(q.eval(left))))
        return result

    r = r.set_domain(sp.QQ)
    beta = (
        -sp.Poly(t.nth(0), p, domain=sp.QQ)
        * sp.Poly(t.nth(1), p, domain=sp.QQ).invert(r)
    ).rem(r)

    def reduce_beta(poly):
        out = sp.Poly(0, p, domain=sp.QQ)
        for val in sp.Poly(poly, b).all_coeffs():
            out = (out * beta + sp.Poly(val, p, domain=sp.QQ)).rem(r)
        return out.as_expr()

    nu = signs(r, reduce_beta(p * (d - m) * J))
    heights = signs(r, reduce_beta(-(d - m) * (3 * d + m)))
    assert len(nu) == 5 and sum(nu) == -1
    cut = sp.Poly(sp.cancel(p**3 * G.subs(b, -1 / p)), p)
    Ds = (
        p**2 / 2
        + 2 / p**3
        - P0 * p
        - 2 * Q0 / p
        + (n - m * Q0) / p
        - sp.Rational(a0, 4)
    )
    cut_nu = signs(cut, cut.diff().as_expr())
    cut_lo = signs(cut, D0 - Ds)
    obs = sum(x * y for x, y in zip(nu, heights))
    assert obs == -1 - 2 * sum(t for t, z in zip(cut_nu, cut_lo) if z > 0)
    print("sample K orientations:", nu, "height-weighted sum:", obs)


if __name__ == "__main__":
    assert __debug__
    check_old()
    check_pivots()
    sample()
