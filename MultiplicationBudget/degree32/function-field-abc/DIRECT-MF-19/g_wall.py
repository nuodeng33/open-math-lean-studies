"""G-WALL.md. Exact wall equations, first moments, and exceptional images."""

import sympy as sp

from common_projection import make_rows
from f_infinity import Jet, P, eliminate, kernel, transpose
from fourteen import (
    B,
    G,
    K,
    L,
    S,
    U,
    W,
    a,
    b,
    change,
    divide,
    eps,
    equations,
    jet,
    one,
    pole,
    product,
    t,
    u,
    v,
    zero,
)
from fourteen_jump import det
from g_pole import div, prod
from g_pole import run as check_pole

if not __debug__:
    raise RuntimeError("Use assertions.")


def wall():
    _, _, _, _, _, _, _, _, _, _, _, F, Z, T, ell = make_rows(details=True)
    rows, _ = equations()
    x, y = S[14], S[13]
    p, beta = x - 4 * a, y - 4 * b
    z = 3 * a * y + 3 * b * x - 12 * a * b
    e = [zero, b, a, zero, one]
    D0, rem = divide(S, e)
    M0 = rem[-1]
    Bstar = divide(S, product(e, e))[1][-1]
    A0 = divide(product(e, B), S)[1][-1]
    assert T == S[11] - z
    assert 2 * ell == 2 * T * L - Bstar - B[15]
    c = {1: zero, 2: zero, 4: zero, 18: z}
    c[34] = change(-Bstar, c)
    f0, f1, f2, f3 = [change(row, c) for row in rows[:4]]
    assert f0 == change(A0 - M0, c)
    assert [r0.derivative(4) for r0 in rows[:4]] == [zero, 2 * U, 2 * W, 2 * ell]
    Q = beta * f1 - p * f2
    assert Q.degrees()[3] == 2
    assert (
        f3.degrees()[3] == 3
        and f3.derivative(3).derivative(3).derivative(3) == 12 * p * beta
    )
    assert Q.derivative(29) == beta and f3.derivative(29) == -2 * b
    assert f3.derivative(26) == one and Q.derivative(26) == zero
    assert f3.derivative(3).derivative(10) == 2
    # Both line directions in (R12,R10,R9,R7) preserve Q and f3.
    d, f = x - a, y - b
    for vec in [(one, d, f, z - a * f - b * d), (4 * one, 3 * x, 3 * y, 2 * z)]:
        for r0 in (Q, f3):
            assert (
                sum((r0.derivative(i) * j for i, j in zip((31, 29, 28, 26), vec)), zero)
                == zero
            )
    assert all(
        not r0.derivative(i) for r0 in (f0, f1, f2, f3) for i in (7, 22, 24, 25, 27)
    )
    print("G wall high rows and two translation directions checked")

    # Check regularization. Use u,v,eps for A,B,E in this block.
    split = {34: B[15] + 2 * (ell - t * eps)}
    mid = {1: t * u, 2: t * v, 4: t}

    def reg(q, r):
        assert q.degrees()[4] <= r
        return change(pole(change(q, split), r), mid)

    # G was replaced by its reciprocal in this expression.
    low = [rows[4], rows[4] + rows[5], rows[7] / 2]
    # t^2 times low has zero constant coefficient.
    hrows = [reg(r, 2) for r in low]
    assert all(jet(q, 0) == zero for q in hrows)
    D = beta * u - p * v
    assert [jet(q, 1) for q in hrows] == [D - eps, -D - eps, b * D + beta * eps - T * v]
    for q in hrows:
        for j in (7, 22, 24, 25, 27):
            assert not jet(q, 2).derivative(j)
    print("Leading low rows and independence of first derivative checked")

    # Rebuild the moments q M / N and the derivative of D at the G pole.
    top, left = divide(product(F, F), S)
    P0 = F[:]
    P0[4] = G
    P0[2] = a * G + K * p / 8 - (left[14] + B[14]) / 2
    P0[1] = b * G + K * beta / 8 - (left[13] + B[13]) / 2
    m = [x0 / 2 for x0 in top]
    m[0] += G - K / 8
    M = [g + (K * m[i] if i < len(m) else zero) for i, g in enumerate(S)]
    cc = []
    for i in range(14):
        cc.append(
            M[16 - i]
            - sum((cc[i - j] * P0[12 - j] for j in range(1, min(i, 12) + 1)), zero)
        )
    cc = cc[5:]
    idx = (0, 1, 2, 4)
    assert cc[0] == zero and cc[1] == -U and cc[2] == -W
    assert cc[4] == (y - 3 * b) * U + (x - 3 * a) * W - ell
    disc = det([[cc[i + j] for j in idx] for i in idx])
    assert disc.derivative(4).derivative(4) / 2 == ell**2 - 2 * U * W * T
    d1 = disc.derivative(4).subs({4: 0})
    # Replacing B15 with B15+2ell sets ell to zero.
    d1x = change(d1, {34: 2 * ell + B[15]})
    assert min(m0[1] + m0[2] for m0 in d1x.monoms()) == 2
    for i in idx:
        D0[i] = zero
    Dstar = [zero] * 9
    Dstar[3] = 2 * a * b
    Dstar[5] = 2 * b
    Dstar[6] = 2 * a
    Dstar[8] = one
    H = [Dstar[i] - Z[i] for i in range(9)]
    T0 = D0[:]
    for i in range(9):
        T0[i] -= D0[8] * Z[i] + (D0[8] - L) * H[i]
    eP = product(e, P0)
    JJ = {i: change(M[i] - eP[i] - L * T0[i], c) for i in (8, 6, 5, 3)}
    DD = {i: -2 * (JJ[i] - Dstar[i] * JJ[8]) for i in (6, 5, 3)}
    T1 = DD[3] + (beta - b) * DD[6] + (p - a) * DD[5]
    assert T1 == -f3.derivative(3)
    assert (DD[3] - b * DD[6] - a * DD[5]).derivative(10) == -2
    subx = {18: z, 1: -t * p * v, 2: -t * beta * v}
    assert jet(change(d1x, subx), 2) == -p * beta * v**2 * f3.derivative(3)
    print("Both moment and guard derivatives checked")


def ranks(row):
    S = {i: Jet(i * i + 5 * i + 9) for i in range(15)}
    S[16] = 1
    x, y, z = S[14], S[13], S[11]
    vals = [
        Jet(2 * i * i + 7 * i + 13, grad=[int(i == j) for j in range(20)])
        for i in range(13)
    ]
    q, a, b, j, U, W, g, n2, n1, h, k, ell9, r = vals
    N = {1: n1, 2: n2, 4: g, 8: j}
    if row in ("F", "U", "W", "X"):
        if row in ("U", "X"):
            U = Jet(0)
        if row in ("W", "X"):
            W = Jet(0)
        d = x - a
        f = y - b
        m = z - a * f - b * d
        c = S[12] - a * d
        H6 = S[10] - b * f - d * c
        H5 = S[9] - a * m - f * c
        H3 = S[7] - m * c - a * H5 - b * H6
        N.update(
            {
                12: q,
                10: q * d,
                9: q * f,
                7: q * m,
                6: q * H6 + j * (x - 2 * a) + U,
                5: q * H5 + j * (y - 2 * b) + W,
                3: q * H3
                + j * (z - 2 * a * y - 2 * b * x + 6 * a * b)
                + (y - 3 * b) * U
                + (x - 3 * a) * W,
            }
        )
    else:
        q = Jet(0)
        N.update({6: U, 5: W, 3: r})
        if row in ("Q0", "Q1"):
            N.update({10: k, 7: k * (y - 2 * b) if row == "Q0" else k * y})
        if row == "L":
            N.update({9: ell9, 7: k})
        if row == "P":
            N.update({7: k})
    M = S.copy()
    for i, value in div(prod(N, N), S).items():
        M[i] = M.get(i, 0) + value * pow(2, -1, P)
    M[0] -= q * q * q * q / 8
    Q = prod(M, M)
    Z = prod(N, N)
    R = [Q[i] - Z.get(i, 0) + h * N.get(i, 0) for i in (15, 14, 13, 12, 11, 10, 9, 7)]
    _, pivs, value = eliminate([v.grad for v in R])
    assert len(pivs) == (7 if row == "X" else 8)
    print(row, pivs, value)
    if row == "X":
        normal = kernel(transpose([v.grad for v in R]))
        assert normal == [848, 635, 45, 1006, 458, 999, 527, 1]
        assert (
            4 * normal[3]
            + 3 * (S[14].x * normal[5] + S[13].x * normal[6])
            + 2 * S[11].x * normal[7]
        ) % P == 943
    return value


def laurent(s, tau, I, J, r11):
    p = sp.symbols("p")
    x, y, z = s[14], s[13], s[11]
    H = x * y - 4 * z / sp.S(3)
    a = (x - p) / 4
    b = (y - H / p) / 4

    def residue(k):
        ans = 0
        for i in range(7):
            for j in range(5):
                if 4 * k + 2 * i + 3 * j > 17:
                    break
                ans += (
                    s[4 * k + 2 * i + 3 * j - 1]
                    * (-1) ** (i + j)
                    * sp.binomial(k - 1 + i + j, i + j)
                    * sp.binomial(i + j, i)
                    * a**i
                    * b**j
                )
        return ans

    M = residue(1)
    B = residue(2)
    A = r11 - J * x - I * y + tau * (x * x - s[12]) + a * (J - x * tau) + b * I
    return sp.Poly(sp.cancel(p**4 * (A * B + tau * M)), p), sp.Poly(
        sp.cancel(tau * p**4 * B), p
    )


def examples():
    for s, vals, expected in [
        ([-3, 1, 2, -6, -4, -9, -8, -6, -3, 6, -4, 2, 10, -10, 4], (5, 4, 2, 5), []),
        (
            [-7, 9, 10, 6, -3, -2, -2, -1, -8, 4, -1, 4, 2, 2, -7],
            (-2, -3, 0, 1),
            [1, -1, 1, 1],
        ),
    ]:
        N, Bs = laurent(list(map(sp.Integer, s + [0, 1])), *vals)
        assert N.degree() == 9 and Bs.degree() == 7
        assert N.gcd(Bs).degree() == 0 and N.gcd(N.diff()).degree() == 0
        signs = []
        for (lo, hi), mul in N.intervals(eps=sp.Rational(1, 1000000)):
            assert (
                mul == 1
                and not Bs.count_roots(lo, hi)
                and not N.diff().count_roots(lo, hi)
            )
            if Bs.eval(lo) < 0:
                signs.append(sp.sign(N.diff().eval(lo)))
        assert signs == expected
        print("Eligible signs", signs)


if __name__ == "__main__":
    wall()
    check_pole()
    assert [ranks(i) for i in ("F", "U", "W", "X", "Q0", "Q1", "L", "P")] == [
        730,
        471,
        575,
        721,
        482,
        847,
        159,
        799,
    ]
    examples()
