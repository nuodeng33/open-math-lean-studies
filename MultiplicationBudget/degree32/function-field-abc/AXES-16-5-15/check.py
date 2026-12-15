"""MF-25. Regular real A coverage of the entire ordinary (16,5) section.

Exact integer and rational verification with python-flint. The optional
--cross checks the eight centers against the pinned upstream A formula.
"""

import itertools
import sys

from flint import fmpq as Q
from flint import fmpz as Z
from flint import fmpz_mat as Mat
from flint import fmpz_mpoly_ctx
from flint import fmpz_poly as Poly

if not __debug__:
    raise RuntimeError("Assertions required")
I = [3] + list(range(5, 31))
W = Z(10) ** 24
W2, W3, W4, W5, W6 = [W**i for i in range(2, 7)]


def add(a, b, k=0, c=1):
    for i, p in enumerate(b):
        a[k + i] += c * p


def mul(a, b):
    z = [a[0] * 0 for _ in range(len(a) + len(b) - 1)]
    for k, c in enumerate(a):
        if c:
            add(z, b, k, c)
    return z


def gate(z, jac=False, major=False):
    # z/W is the argument. Output W^6 F, W^5 DF and W^2 guards.
    (
        A,
        B,
        chi,
        d,
        f,
        t6,
        t5,
        t3,
        a,
        b,
        w,
        alpha,
        v8,
        v6,
        v5,
        v4,
        v3,
        v2,
        v1,
        v0,
        q,
        j,
        n4,
        n2,
        n1,
        r12,
        r8,
    ) = z
    sign = 1 if major else -1
    O = z[0] * 0
    C = [O, O, O, chi, O, B, A, O, O + W]
    T = [x * W for x in [O, O, O, t3, O, t5, t6, chi, O, f, d, O, O + W]]
    T[7] += A * f + B * d + sign * 2 * A * B
    e = [O, b, a, O, O + W]
    D = T[:]
    add(D, C, c=w)
    M = mul(D, e)
    add(M, T, c=alpha)
    add(M, [v0, v1, v2, v3, v4, v5, v6, O, v8], c=W2)
    N = [q * t for t in T]
    add(N, C, c=j * W)
    add(N, [O, n1, n2, O, n4], c=W2)
    Y = mul(M, M)
    add(Y, mul(N, N), c=sign)
    add(Y, T, c=r12 * W3)
    add(Y, C, c=r8 * W4)
    F = [Y[i] for i in I]
    G = [
        chi * W + 2 * d * f + sign * 3 * (A * f + B * d) + 4 * A * B,
        chi * W + sign * (A * b + B * a) + 2 * a * b,
        q * W,
        b * W,
    ]
    if not jac:
        return F, G
    assert not major and Y[32] == W6 and Y[31] == 0
    K, H = [2 * t for t in M], [-2 * t for t in N]
    KE = mul(K, e)
    JT = KE[:]
    add(JT, K, c=alpha)
    add(JT, H, c=q)
    JT[0] += r12 * W3
    JC = [w * t for t in KE]
    add(JC, H, c=j * W)
    JC[0] += r8 * W4

    def col(p, k=0, c=1):
        return [c * p[i - k] if k <= i < k + len(p) else O for i in I]

    J = [col(JC, k) for k in (6, 5, 3)] + [col(JT, k, W) for k in (10, 9, 6, 5, 3)]
    for i, c in enumerate((f - 2 * B, d - 2 * A, W, B, A)):
        add(J[i], col(JT, 7), c=c)
    KD = mul(K, D)
    J += [col(KD, 2), col(KD, 1), col(mul(KE, C)), col(mul(K, T))]
    J += [col(K, k, W2) for k in (8, 6, 5, 4, 3, 2, 1, 0)]
    J += [col(mul(H, T)), col(mul(H, C), 0, W)]
    J += [col(H, k, W2) for k in (4, 2, 1)]
    J += [col(T, 0, W3), col(C, 0, W4)]
    return F, G, J


def algebra():
    K = fmpz_mpoly_ctx.get(["v" + str(i) for i in range(27)], ordering="lex")
    z = list(K.gens())
    v = [t * W for t in z]
    F, G, J = gate(v, True)
    A, B, chi, d, f, _, _, _, a, b = z[:10]
    assert G == [
        g * W2
        for g in (
            chi - A * (f - B) - B * (d - A) + 2 * (d - A) * (f - B),
            chi - A * b - B * a + 2 * a * b,
            z[20],
            b,
        )
    ]
    assert all(
        J[j][i] * W == f.derivative(j) for i, f in enumerate(F) for j in range(27)
    )
    assert sum(map(len, F)) == 1544
    assert all(f.total_degree() <= 6 for f in F)
    assert all(sum(m[20:25]) % 2 == 0 for f in F for m in f.monoms())
    H, L = gate(v, major=True)
    for f, h in zip(F + G, H + L):
        dic = h.to_dict()
        assert all(t >= 0 for t in dic.values())
        assert all(abs(u) <= dic[m] for m, u in f.to_dict().items())
    weights = [
        2,
        3,
        5,
        2,
        3,
        6,
        7,
        9,
        2,
        3,
        4,
        4,
        8,
        10,
        11,
        12,
        13,
        14,
        15,
        16,
        4,
        8,
        12,
        14,
        15,
        20,
        24,
    ]
    for i, f in zip(I + [27, 27, 28, 29], F + G):
        assert all(sum(a * b for a, b in zip(weights, m)) == 32 - i for m in f.monoms())
    print("A: all monomials, guards, derivatives, majorants and weights checked.")


def cross(V, F, J):
    # The original implementation uses fractions.Fraction internally.
    # Each scalar input has degree at most six, so the centered difference
    # here recovers its derivative exactly.
    from a_orientation import QQ, ordered

    def raw(z):
        return ordered([QQ(int(x), int(W)) for x in z] + [QQ(0)] * 4)[0]

    z = [p[0] for p in V]
    Y = raw(z)
    assert all(int(f[0]) == int(W6) * Y[i] for f, i in zip(F, I))
    for col in range(27):
        deriv = [0] * 27
        for step, c in ((1, 45), (2, -9), (3, 1)):
            a, b = z[:], z[:]
            a[col] += step * W
            b[col] -= step * W
            u, v = raw(a), raw(b)
            for i, k in enumerate(I):
                deriv[i] += c * (u[k] - v[k])
        assert all(int(p[0]) * 60 == int(W5) * x for p, x in zip(J[col], deriv))


def absolute(M):
    return Mat([[abs(x) for x in r] for r in M.tolist()])


def block(J, k):
    return Mat([[p[k] for p in col] for col in J]).transpose()


def error(F, Y, k):
    return Mat([[f[k] - y[k]] for f, y in zip(F, Y)])


def envelope(p):
    return sum(map(abs, p.coeffs()))


def certify(sign, left, right, seed):
    n, m, delta = 14, 7, Q(1, 10**7)
    a, h, d = left + right, right - left, 128
    assert W6 % d == 0
    t = Poly([a, h]) * (W6 // d)
    Y = [sign * (W6 - t) if i == 16 else t if i == 5 else Poly() for i in I]
    # First construct a predictor. Newton steps need no convergence test.
    V = [Poly([s]) for s in seed]
    for _ in range(8):
        F, _, J = gate(V, True)
        R = block(J, 0).solve(error(F, Y, 0))
        for i, z in enumerate(V):
            x = R[i, 0]
            z[0] -= x.p // x.q
    D0 = block(gate(V, True)[2], 0)
    B0 = Mat([[x.p * W6 // x.q for x in r] for r in D0.inv().tolist()])
    for k in range(1, n + 1):
        F, _ = gate(V)
        R = B0 * error(F, Y, k)
        for i, z in enumerate(V):
            z[k] = -R[i, 0] // W6
    F, G, J = gate(V, True)
    if "--cross" in sys.argv:
        cross(V, F, J)
    # Re-evaluate the entire polynomials, including degrees beyond n and m.
    err = Q(max(envelope(f - y) for f, y in zip(F, Y)), W6)
    nj = max(len(p) for col in J for p in col)
    JJ = [block(J, k) for k in range(nj)]
    assert nj > m and block(J, 0) == D0
    # B contains coefficients of W times the approximate inverse.
    # loss majorizes each entry of W^6 (B(x) DF(V(x)) - I), for
    # B(x), V(x) in unscaled coordinates, uniformly on [-1,1].
    B = [B0]
    loss = absolute(B0 * D0 - Mat([[int(i == j) for i in I] for j in I]) * W6)
    for k in range(1, m + 1):
        C = sum((B[i] * JJ[k - i] for i in range(k)), Mat(27, 27))
        H = Mat([[-x // W6 for x in r] for r in (C * B0).tolist()])
        B.append(H)
        loss += absolute(C + H * D0)
    # For degrees >m use an entrywise convolution bound.
    BB = [absolute(M) for M in B]
    A = sum(BB, Mat(27, 27))
    Jtail = [absolute(M) for M in JJ]
    for i, b in enumerate(BB):
        loss += b * sum(Jtail[m + 1 - i :], Mat(27, 27))
    # W times the weights in the source norm.
    weights = [sum(row) for row in A.tolist()]
    assert min(weights) > 0
    r = 2 * (err + delta)
    top = [Poly([envelope(z) + 1 + r.p * w // r.q, w]) for w, z in zip(weights, V)]
    H, L = gate(top, major=True)
    b = loss * Mat([[w] for w in weights])
    c = A * Mat([[2 * f[2]] for f in H])
    defect = max(Q(b[i, 0], W6 * w) for i, w in enumerate(weights))
    lip = max(Q(c[i, 0], W6 * w) for i, w in enumerate(weights))
    margin = min((2 * abs(g[0]) - envelope(g) - r * l[1]) / W2 for g, l in zip(G, L))

    signs = tuple(1 if g[0] > 0 else -1 for g in G)
    expected = (
        (1, 1, 1, 1) if sign < 0 else (-1, 1, 1, -1) if left < 16 else (1, -1, 1, -1)
    )
    assert signs == expected
    test = defect + r * lip / 2
    assert test < Q(43, 100) and margin > Q(14, 100)
    print(
        f"{sign:+d} [{left},{right}]/64  1000*(defect+rH/2) < {int(1000 * test) + 1}"
        f"  1000*margin >= {int(1000 * margin)}"
    )
    return [z[0] for z in V]


# Sign of the sixteenth slot, breakpoints times 64, initial data times 10000.
ROWS = [
    (
        -1,
        (0, 16, 64),
        [
            -5787,
            -2509,
            4753,
            -6164,
            -5191,
            3463,
            -3866,
            -356,
            6164,
            5191,
            2405,
            1394,
            -2192,
            -1131,
            -2446,
            436,
            4672,
            2400,
            -3707,
            -3070,
            6939,
            -101,
            6120,
            -22,
            514,
            -2934,
            9491,
        ],
    ),
    (
        1,
        (0, 1, 3, 7, 16),
        [
            1134,
            21498,
            -12541,
            9259,
            1432,
            -7055,
            501,
            -1445,
            -9259,
            -1432,
            390,
            8183,
            -5526,
            7049,
            -2033,
            454,
            1648,
            -576,
            872,
            3309,
            3422,
            669,
            -2806,
            2890,
            1971,
            1961,
            -968,
        ],
    ),
    (
        1,
        (16, 32, 64),
        [
            -23063,
            266,
            -449,
            -10652,
            2813,
            12749,
            2795,
            8324,
            10652,
            -2813,
            -741,
            12089,
            -16234,
            -16450,
            -11801,
            4474,
            -11598,
            -1647,
            1923,
            3183,
            4132,
            2794,
            -1271,
            -2024,
            2452,
            678,
            -1209,
        ],
    ),
]


def run():
    algebra()
    ends = {-1: 0, 1: 0}
    count = 0
    for sign, knots, values in ROWS:
        assert len(values) == 27
        seed = [v * (W // 10000) for v in values]
        for left, right in itertools.pairwise(knots):
            assert ends[sign] == left < right <= 64
            seed = certify(sign, left, right, seed)
            ends[sign] = right
            count += 1
    assert ends == {-1: 64, 1: 64} and count == 8
    print(
        "Both closed segments pass with simultaneous +/-1e-7 ordinary coefficient perturbations."
    )
    if "--cross" in sys.argv:
        print(
            "Cross: upstream output and all 27 Jacobian columns match at all eight centers."
        )


if __name__ == "__main__":
    run()
