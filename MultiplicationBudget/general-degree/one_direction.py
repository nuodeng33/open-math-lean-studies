"""One true real product direction in the degree-44 factor pencil.

Run with python-flint and assertions enabled. All proposals are rational
numbers. The proof uses real balls for both the contraction and the
Sylvester test, independently of a numerical root finder.
"""

from flint import arb, arb_mat, arb_poly, ctx

if not __debug__:
    raise RuntimeError("enable assertions")

SEED = (
    34294356686721860,
    37500000000000000,
    -25720767515041400,
    -2397815741368159,
    -22505671575661228,
    2868801250090158,
    -6561591960431529,
    22809856042503692,
    6114379931052179,
    4394614880087874,
    670323989164252,
    -17046468005382360,
    8081743008828710,
    116846730565801,
    2162421794182405,
    39682700634407144,
    -16338608955551446,
    9496904647311012,
    18608260853369052,
    3330467848956820,
    69775956014162,
    4166565509099222,
    1548278361909072,
    -408874566271136,
    668751654951078,
    461646767246873,
    233266404937996,
    102684820523766,
    102194865560306,
    10028287538482,
    29770174293944156,
    -2270695801377834,
    34462120608191,
    -84557704374563,
    -39479055217143,
    5039902580744,
    -123282125282,
    -53910348213,
    3814741739,
    -7263086900,
    -2491372549,
    -63612288,
    -287025289,
)
N = 43


def X(j):
    return arb_poly([0] * j + [1])


def form(c, basis):
    return sum((v * a for v, a in zip(basis, c, strict=True)), arb_poly())


def data(z):
    x, S, Q = X(1), X(2), X(4)
    L = Q - S * arb("0.5") + x * z[0]
    H = X(8) + form(z[1:7], [X(i) for i in (6, 5, 4, 3, 2, 1)])
    T = H * L
    U = [H, Q, S, x]
    V = [T, *U, X(0)]
    low = [X(i) for i in range(6, -1, -1)]
    left = T + form(z[7:11], U)
    right = T + form(z[11:15], U)
    A = left * right
    C = form(z[16:23], low)
    G = H * H * (L + z[15]) + H * C + form(z[23:30], low)
    F = A + G * z[30] + form(z[31:37], V)
    Y = F * G + form(z[37:43], V)
    return H, L, T, U, V, low, left, right, A, C, G, F, Y


def evaluate(z):
    H, L, _T, U, V, low, left, right, _A, C, G, F, Y = data(z)
    # dY = G dA + (F+bG) dG + G^2 db + G dF0 + dE.
    Q = F + G * z[30]
    dT = (left + right + z[31]) * G + z[37]
    dH = (
        (right * z[7] + left * z[11] + z[32]) * G
        + z[38]
        + Q * (H * (L + z[15]) * 2 + C)
        + dT * L
    )
    dL = Q * H * H + dT * H
    columns = [dL * X(1)] + [dH * X(i) for i in (6, 5, 4, 3, 2, 1)]
    columns += [right * G * v for v in U] + [left * G * v for v in U]
    columns += [Q * H * H] + [Q * H * v for v in low] + [Q * v for v in low]
    columns += [G * G] + [G * v for v in V] + V
    assert len(columns) == N and max(f.degree() for f in columns) <= 42
    assert Y.degree() == 44 and Y[44] == 1 and Y[43] == 0
    J = arb_mat([[v[i] for v in columns] for i in range(N)])
    return arb_mat([[Y[i]] for i in range(N)]), J


def pencil(z):
    H, L, T, _U, V, _, _left, _right, A, _C, G, _F, _Y = data(z)
    x, S = X(1), X(2)
    d, e = L[2], L[1]
    u, v = H[6], H[5]
    U0, V0 = u - 2 * d, v - 2 * e
    h = H[3] - u * e - v * d + 2 * d * e
    assert not h.contains(0)
    print("residue", h)
    tail = [H * H, H * S, H * x, L * S, L * x, x * S]
    early = [H, L, S, x]
    base = [*V, T * T, *[T * r for r in early], *tail]
    rows = [*range(7), *range(8, 15), 16, 20, 24]
    matrix = arb_mat([[v[j] for v in base] for j in rows])
    projector = matrix.inv()

    def project(v):
        return (projector * arb_mat([[v[j]] for j in rows])).entries()

    a0, a1 = project(A), project(G)
    L0, L1 = form(a0[7:11], early), form(a1[7:11], early)
    g0, g1, g2 = [project(v)[11:] for v in [L0 * L0, L0 * L1 * 2, L1 * L1]]
    p, a, b, c, d1, e1 = [
        arb_poly([r - 4 * m, s - 4 * n, t])
        for r, s, t, m, n in zip(g0, g1, g2, a0[11:], a1[11:], strict=True)
    ]
    delta = a * V0 - b * U0
    n = c * V0 - d1 * U0
    w = b * c - a * d1
    r1 = p * n * n - w * delta
    r2 = (p * e1 * 2 - a * b) * delta + w * p * (2 * h)
    for f in (r1, r2):
        assert f[0].contains(0) and f[6].contains(0)
    r1, r2 = (arb_poly([f[i] for i in range(1, 6)]) for f in (r1, r2))
    syl = arb_mat(
        [
            (([arb(0)] * i) + [f[j] for j in range(5)] + [arb(0)] * (3 - i))
            for f in (r1, r2)
            for i in range(4)
        ]
    )
    return p, delta, r1, r2, syl.det()


def main():
    ctx.prec = 275
    point = [arb(v) / 10**17 for v in SEED]
    for _ in range(11):
        f, J = evaluate(point)
        u = J.solve(f)
        point = [(z - u[i, 0]).mid() for i, z in enumerate(point)]
    f, J = evaluate(point)
    B = J.inv().mid()
    R = arb(2) ** -100
    box = [v + arb(0, R) for v in point]
    _, JJ = evaluate(box)
    err = arb_mat([[int(i == j) for j in range(N)] for i in range(N)]) - B * JJ
    for i in range(N):
        assert sum(abs(err[i, j]) for j in range(N)) < arb(1) / 4
        assert sum(abs(B[i, j]) for j in range(N)) < 2**34
        assert abs((B * f)[i, 0]) < arb(2) ** -180
    print("43 rows, radius 2^-100, defect < 1/4, inverse norm < 2^34")
    p, delta, r1, r2, resultant = pencil(box)
    assert arb(2) ** -180 + arb(2) ** 34 * arb(2) ** -135 + R / 4 < R
    assert p[0] > arb("0.08") and delta[0] < -arb("0.009")
    assert abs(r1[4]) > arb(2) ** -17 and abs(r2[4]) > arb(2) ** -11
    assert resultant < -(arb(2) ** -150)
    print("quartic resultant", resultant)
    for m, sign in (("-0.599313", 1), ("0.515264", -1)):
        lo, hi = arb(m) - arb(2) ** -19, arb(m) + arb(2) ** -19
        position = arb(m) + arb(0, arb(2) ** -19)
        assert r1(lo) * r1(hi) < 0 and not r1.derivative()(position).contains(0)
        assert p(position) > arb(1) / 32
        assert abs(delta(position)) > arb(1) / 128
        shift = position * r2(position) / (8 * p(position) * delta(position))
        assert sign * shift > arb(2) ** -14
        print("real position", position, "cubic correction", shift)
    print("PASS")
    return point, box, p, delta, r1, r2, resultant


if __name__ == "__main__":
    main()
