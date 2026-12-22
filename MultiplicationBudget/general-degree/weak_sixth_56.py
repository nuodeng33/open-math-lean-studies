"""Uniform weak 56-degree realization, using python-flint and assertions."""

from flint import arb, arb_mat, arb_poly, ctx

if not __debug__:
    raise RuntimeError("enable assertions")

SEED = (
    -49600000000000,
    -39200000000000,
    17384418818257,
    43747200000000,
    18968984034987,
    -30115472690211,
    41952659314944,
    -70490979710480,
    -57317958352495,
    -59131718410869,
    13644011997572,
    53955609444922,
    22535233691251,
    -18341673529008,
    14670842390494,
    -4457208396241,
    1777312128921,
    -1592605148266,
    -6454935042425,
    -1922592941891,
    4714278950079,
    -359969985679,
    -18698010772310,
    -31055641180813,
    6103916462537,
    -38009924867561,
    19346723168237,
    22697999958966,
    -10178452007459,
    4073095069892,
    6711573651323,
    -5465853412705,
    394160114677,
    -362859819283,
    -1705741271828,
    2320284123490,
    35120238493,
    47235965332,
    16401972523,
    -9200138485,
    8820411064,
    6213418607,
    -3216736221,
    28207257366079,
    -46316174400438,
    7586735601746,
    10109613157109,
    908248170609,
    -20362327839,
    19548496093,
    -97064474,
    -259891428,
    -148420508,
    -105505055,
    -49799571,
)


def X(i):
    return arb_poly([0] * i + [1])


def linear(c, basis):
    return sum((p * x for p, x in zip(basis, c, strict=True)), arb_poly())


def mat(cols, n):
    return arb_mat([[p[j] for p in cols] for j in range(n)])


def data(z, d, e):
    def shifts(p, ii):
        return [p * X(i) for i in ii]

    L = X(4) + d * X(2) + e * X(1)
    head = [6, 5, 4, 3, 2, 1]
    H = X(8) + linear(z[:6], [X(j) for j in head])
    T = H * L
    V = [T, H, X(4), X(2), X(1), X(0)]
    low = [X(j) for j in range(6, -1, -1)]
    R = L * L + z[6] * L + z[7]
    S = L + z[22]
    A = linear(z[8:15], low)
    C = linear(z[23:30], low)
    F = H * H * R + H * A + linear(z[15:22], low)
    G = H * H * S + H * C + linear(z[30:37], low)
    Y = F * G + linear(z[37:43], V)
    D = T + linear(z[43:48], V[1:])
    N = D * Y + z[48] * F + z[49] * G + linear(z[50:55], V[1:])

    def columns(a, b, c):
        return (
            shifts(c, head)
            + [a * H * H * L, a * H * H]
            + [a * H * p for p in low]
            + [a * p for p in low]
            + [b * H * H]
            + [b * H * p for p in low]
            + [b * p for p in low]
        )

    f = 2 * H * R + A
    g = 2 * H * S + C
    t = z[37] * L + z[38]
    a, b = D * G + z[48], D * F + z[49]
    J = columns(a, b, a * f + b * g + D * t + Y * (L + z[43]) + z[50])
    J += [D * p for p in V] + [Y * p for p in V[1:]] + [F, G] + V[1:]
    assert len(J) == 55 and N[56] == 1 and N[55] == 0

    def lower(correction):
        return mat(columns(G, F, G * f + F * g + t + correction) + V, 43)

    return mat([N], 55), mat(J, 55), D, [F, G] + V[1:], lower, L


def norm(A):
    return max(sum(abs(x) for x in row) for row in A.tolist())


def check(J, B):
    n = J.nrows()
    I = arb_mat([[int(i == j) for j in range(n)] for i in range(n)])
    assert norm(B) < 2**19
    assert norm(I - B * J) < arb("0.25")


def divide(f, D):
    q = arb_poly()
    for j in range(f.degree(), 11, -1):
        t = f[j] * X(j - 12)
        q = q + t
        f = f - D * t
    return q, f


def main():
    ctx.prec = 256
    d, e = arb(31) / 50, arb(49) / 100
    z = [arb(b) / 10**14 for b in SEED]
    for _ in range(5):
        f, J, *_ = data(z, d, e)
        z = [(x - t).mid() for x, t in zip(z, J.solve(f).entries(), strict=True)]
    B = data(z, d, e)[1].inv().mid()
    delta = arb(0, arb(2) ** -90)
    d, e = d + delta, e + delta
    box = [x + arb(0, arb(2) ** -60) for x in z]
    _, J, D, W, lower, L = data(box, d, e)
    check(J, B)
    r = norm(B * data(z, d, e)[0])
    assert r < arb(2) ** -64
    h = box[3] - box[0] * e - box[1] * d + 2 * d * e
    assert h > arb("1.5")
    print("inverse", norm(B).str(7), "central correction", r.str(7), "h", h.str(9))

    (a, f), (b, g) = [divide(P, D) for P in W[:2]]
    M = [f, g, *W[2:]]
    minor = arb_mat([[P[j] for P in M] for j in [11, 10, 8, 4, 2, 1, 0]]).det()
    assert abs(minor) > arb("0.01")
    # The quotient correction belongs to V. Its first two entries
    # on T,H are found from the pivots at 12 and 8.
    Q = box[48] * a + box[49] * b
    T8 = D[8] - box[43]
    for c in [arb(0), Q[12] * L + (Q[8] - Q[12] * T8)]:
        A = lower(c)
        check(A, A.mid().inv().mid())
    print("residue minor", minor.str(9), "both lower maps regular")
    print("PASS")


if __name__ == "__main__":
    main()
