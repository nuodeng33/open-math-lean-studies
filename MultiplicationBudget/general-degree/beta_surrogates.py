"""One weak chart spanning all three scalar questions, independent verification.
Usage: python -B beta_surrogates.py (requires python-flint).
"""

from flint import arb, arb_mat, arb_poly, ctx

if not __debug__:
    raise RuntimeError("enable assertions")
SEED = (
    -9375000000000,
    0,
    -103907771577408,
    0,
    34199667795961,
    122507732008192,
    112112819706703,
    293852573503483,
    9659674545715,
    -260258855075091,
    376461635111783,
    134514745429183,
    -113054855401242,
    -15645012684425,
    228260245124262,
    -55036339440439,
    -14233227824507,
    327698889584508,
    -133142507721845,
    654133606434132,
    2480703563554,
    -388298797566344,
    307619829102928,
    -45452124959862,
    -490030928032768,
    440955610316909,
    -61253866004096,
    -250127833885222,
    -1247173448290802,
    4785282594327,
    757211893824390,
    -1059603281524691,
    137385849413798,
    540509247619398,
    1589098504795316,
    -106560790986233,
    275913825587394,
    136087238519921,
    -5665870966351637,
    -12809159895227350,
    1074363247454652,
    5771718920289365,
    1071370067075154,
)


def X(i):
    return arb_poly([0] * i + [1])


def lin(c, P):
    return sum((a * b for a, b in zip(c, P, strict=True)), arb_poly())


def data(z, e=0):
    L = X(4) + X(2) * arb("0.125") + e * X(1)
    hs = [X(i) for i in [6, 5, 4, 3, 2, 1]]
    lo = [X(i) for i in range(6, -1, -1)]
    H = X(8) + lin(z[:6], hs)
    T = H * L
    V = [T, H, X(4), X(2), X(1), X(0)]
    M = L * L + z[6] * L + z[7]
    R = L + z[22]
    A = lin(z[8:15], lo)
    C = lin(z[23:30], lo)
    F = H**2 * M + H * A + lin(z[15:22], lo)
    G = H**2 * R + H * C + lin(z[30:37], lo)
    Y = F * G + lin(z[37:43], V)
    P = G * (2 * H * M + A) + F * (2 * H * R + C) + z[37] * L + z[38]
    J = (
        [P * p for p in hs]
        + [G * H**2 * L, G * H**2]
        + [G * H * p for p in lo]
        + [G * p for p in lo]
    )
    J += [F * H**2] + [F * H * p for p in lo] + [F * p for p in lo] + V
    assert len(J) == 43 and Y.degree() == 44 and Y[44] == 1 and Y[43] == 0
    return (
        H,
        L,
        T,
        F,
        G,
        arb_mat([[Y[i]] for i in range(43)]),
        arb_mat([[p[i] for p in J] for i in range(43)]),
    )


def div(A, B, n):
    R = []
    for i in range(n + 1):
        R.append((A[i] - sum(R[i - j] * B[j] for j in range(1, i + 1))) / B[0])
    return R


def sqrt(A):
    R = [arb(1)]
    for i in range(1, len(A)):
        R.append((A[i] - sum(R[j] * R[i - j] for j in range(1, i))) / 2)
    return R


def head(z):
    H, L, _T, F, G, _, _ = data(z)
    A, B, C, D, I, J = div(
        [F[24 - i] for i in range(12)], [G[20 - i] for i in range(12)], 11
    )[6:]
    u, v, d, e = H[6], H[5], L[2], L[1]
    a = d - (D + d * B + e * A) / (2 * B)
    b = e - (D + d * B + e * A) / (2 * A)
    Q = [arb(1), arb(0), a, b] + [arb(0)] * 8
    W = sqrt(div([G[20 - i] for i in range(10)], Q, 9))
    k = W[9]
    m = -div(W, Q, 5)[5] / 2
    det = arb_mat(
        [
            [A, u - d - a, I + a * C + b * B],
            [B, v - e - b, J + a * D + b * C],
            [m, 0, k],
        ]
    ).det()
    print("alternative histories", A.str(14), B.str(14), det.str(14))
    assert abs(A) > arb(".4") and abs(B) > 4 and abs(det) > arb(".3")


def marks(z):
    H, L, T, F, G, _, _ = data(z)
    X1, S = X(1), X(2)
    lp = L + (H[6] - 2 * L[2]) * S + (H[5] - 2 * L[1]) * X1
    basis = [
        H**2,
        T * S,
        T * X1,
        T,
        H * X(3),
        H * S,
        H * X1,
        H,
        X(7),
        L * S,
        L * X1,
        L,
        X(3),
        S,
        X1,
        X(0),
    ]
    degrees = [16] + list(range(14, -1, -1))

    def rep(A):
        R = arb_mat([[B[j] for B in basis] for j in degrees]).solve(
            arb_mat([[A[j]] for j in degrees])
        )
        return [R[i, 0] for i in range(len(basis))]

    V = rep(T * lp)
    W = rep(G - T * H)
    rf = rep(F - T * T - z[6] * T * H)[4]
    c, f = W[1:3]
    u = H[6] - 2 * L[2]
    v = H[5] - 2 * L[1]
    # Z, N, b
    Z = [V[i] for i in (0, 5, 6, 9, 10, 12)]
    b = arb_poly([0, 1])
    n = [W[i] - b * V[i] for i in (0, 5, 6, 9, 10, 12)]
    a = n[0]
    C = n[1] - a * (c + b * u)
    J = n[2] - a * (f + b * v)
    y1 = n[3] - b * C
    y2 = n[4] - b * J
    y3 = n[5] - (c + b * u) * J - (f + b * v) * C
    # At the monomial, h=v=0 exactly by the top equations.
    P = f * y1 - c * y2
    Q = y3
    M = arb_mat(
        [
            [arb(0)] * i + [p[k] for k in range(d + 1)] + [arb(0)] * (4 - i - d)
            for p, d in [(P, 3), (Q, 2)]
            for i in range(5 - d)
        ]
    )
    det = M.det()
    zeta = u * f - v * c
    psi = u * Z[2] - v * Z[1]
    print(
        "finite mark defect",
        rf.str(14),
        "infinite guard",
        zeta.str(14),
        psi.str(14),
        "resultant",
        det.str(14),
    )
    assert abs(rf) > 1 and abs(u) > arb("0.34") and abs(f) > 4
    assert abs(zeta) > 1 and abs(psi) < arb("0.5")
    assert abs(det) > 1


def main():
    ctx.prec = 320
    x = [arb(v) / 10**14 for v in SEED]
    for _ in range(7):
        *_, f, J = data(x)
        v = J.solve(f)
        x = [(w - v[i, 0]).mid() for i, w in enumerate(x)]
    *_, f, J = data(x)
    B = J.inv().mid()
    r = arb(2) ** -90
    box = [z + arb(0, r) for z in x]
    *_, _, JJ = data(box, arb(0, arb(2) ** -125))
    *_, ff, _ = data(x, arb(0, arb(2) ** -125))
    E = arb_mat([[int(i == j) for i in range(43)] for j in range(43)]) - B * JJ
    err = B * ff
    for i in range(43):
        assert sum(abs(B[i, j]) for j in range(43)) < 2**24
        assert sum(abs(E[i, j]) for j in range(43)) < arb("0.25")
        assert abs(err[i, 0]) < arb(2) ** -96
    print(
        "box 2^-90, e and targets 2^-125, inverse below 2^24, defect below 1/4, central residual below 2^-96"
    )
    head(box)
    marks(box)
    print("PASS")


if __name__ == "__main__":
    main()
