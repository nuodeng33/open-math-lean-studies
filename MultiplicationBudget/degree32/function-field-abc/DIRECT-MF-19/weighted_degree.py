"""WEIGHTED-DEGREE.md. Exact witnesses mod 1009. Run python -B weighted_degree.py."""

from f_infinity import OUT, Jet, P, W, det, dot, kernel, square, transpose
from f_primitive import volume

if not __debug__:
    raise RuntimeError("Keep assertions enabled")


def parity(order):
    return (-1) ** sum(x > y for i, x in enumerate(order) for y in order[i + 1 :])


def chart(z, axis):
    # The last seven coordinates are fixed H.  Axis 1 uses R in place of k.
    X = [Jet(x, [int(i == j) for j in range(20)]) for i, x in enumerate(z[:20])]
    q, d, f, j, p, v, R, g, n1, n2, r, s, *low = X
    x, y, m12, c, m10, m9, m7 = z[20:]
    k = p * R if axis else R
    a, b = x - d, y - f
    G = c - a * f - b * d
    A, B = d - a, f - b
    C = G - a * B - b * A
    u = m12 - a * d
    H6 = m10 - b * f - d * u
    H5 = m9 - a * G - f * u
    H3 = m7 - G * u - a * H5 - b * H6
    L = k + (y - 3 * b) * p + (x - 3 * a) * v
    N = {
        12: q,
        10: q * d,
        9: q * f,
        8: j,
        7: q * G,
        6: q * H6 + j * A + p,
        5: q * H5 + j * B + v,
        4: g,
        3: q * H3 + j * C + L,
        2: n2,
        1: n1,
    }
    lead = 2 * v if axis else 2 * p * v
    D = {8: lead, 6: lead * A + R * p, 5: lead * B + R * v, 3: lead * C + R * L}
    M = dict(zip(W, low, strict=True))
    M.update({16: 1, 14: x, 13: y, 12: m12, 11: c, 10: m10, 9: m9, 7: m7})
    out = [square(M, i) - square(N, i) + r * N.get(i, 0) + s * D.get(i, 0) for i in OUT]
    J = [o.grad for o in out]
    assert det(J) == volume(z, axis)
    # Check the j pivot for tau on this chart. H and S8 suffice for N^2/S.
    inv = [1]
    for i in range(1, 10):
        inv.append(-sum(inv[i - l] * M.get(16 - l, 0) for l in range(1, i + 1)))
    # S8 and M8 differ, but that term multiplies (N^2)_23 = 0.
    tau = -sum(square(N, 15 + i) * inv[i] for i in range(10))
    T = c - 3 * a * y - 3 * b * x + 12 * a * b
    assert tau.grad[3] == (-2 * q * T).x
    return [v.x for v in out], J


def original(u):
    # J14 §2 in its stated source order. All calculations are mod P.
    A, B, chi, d, f, t6, t5, t3, a, b, omega, alpha = u[:12]
    q, j, n4, n2, n1, r12, r8 = u[20:]
    D = {8: 1, 6: A, 5: B, 3: chi}
    T = {12: 1, 10: d, 9: f, 7: chi + A * f + B * d - 2 * A * B, 6: t6, 5: t5, 3: t3}
    E = {4: 1, 2: a, 1: b}
    M = dict(zip(reversed(W), u[12:20], strict=True))
    N = {4: n4, 2: n2, 1: n1}
    for i in range(13):
        t, h = T.get(i, 0), D.get(i, 0)
        M[i] = M.get(i, 0) + alpha * t
        for l, val in E.items():
            M[i + l] = M.get(i + l, 0) + val * (t + omega * h)
        N[i] = N.get(i, 0) + q * t + j * h
    return [
        (
            sum(M[i] * M.get(k - i, 0) for i in M)
            - sum(N[i] * N.get(k - i, 0) for i in N)
            + r12 * T.get(k, 0)
            + r8 * D.get(k, 0)
        )
        % P
        for k in SLOTS
    ]


def inverse(z):
    q, d, f, j, p, v, k, g, n1, n2, r, s, *low = z[:20]
    x, y, m12, c, m10, m9, m7 = z[20:]
    a, b = x - d, y - f
    G = c - a * f - b * d
    A = d - a + k * pow(2 * v, -1, P)
    B = f - b + k * pow(2 * p, -1, P)
    chi = G - A * f - B * d + 2 * A * B
    omega = (j - 2 * p * v * pow(k, -1, P)) * pow(q, -1, P)
    alpha = m12 - a * d - omega
    t6 = m10 - b * f - omega * (A + a) - alpha * d
    t5 = m9 - a * G - omega * (B + b) - alpha * f
    t3 = m7 - a * t5 - b * t6 - omega * (chi + a * B + b * A) - alpha * G
    base = {
        8: a * t6 + b * G + omega * a * A,
        6: b * t5 + omega * b * B + alpha * t6,
        5: a * t3 + omega * a * chi + alpha * t5,
        4: b * t3 + omega * b * chi,
        3: alpha * t3,
    }
    low = [y - base.get(i, 0) for i, y in zip(W, low, strict=True)]
    return [
        v % P
        for v in [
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
            omega,
            alpha,
            *reversed(low),
            q,
            j,
            g,
            n2,
            n1,
            q * r,
            j * r + 2 * p * v * s,
        ]
    ]


SLOTS = (3, *range(5, 31))


def check_order(z):
    vals, J = chart(z, 0)
    u = inverse(z)
    output = dict(zip(SLOTS, original(u), strict=True))
    assert [output[i] for i in OUT] == vals
    high = {16: 1, **dict(zip([14, 13, 12, 11, 10, 9, 7], z[20:], strict=True))}
    for i in [30, 29, 28, 27, 26, 25, 23]:
        assert output[i] == sum(v * high.get(i - j, 0) for j, v in high.items()) % P
    cols = []
    for i in range(27):
        # In any one input the original map has degree at most six.
        col = [0] * 27
        for h, weight in [(1, 45), (2, -9), (3, 1)]:
            plus, minus = u.copy(), u.copy()
            plus[i] += h
            minus[i] -= h
            for k, (a, b) in enumerate(
                zip(original(plus), original(minus), strict=True)
            ):
                col[k] += weight * (a - b)
        cols.append([x * pow(60, -1, P) % P for x in col])
    assert det(cols) == 128 * det(J) % P != 0
    alt = z.copy()
    alt[6] = z[6] * pow(z[4], -1, P) % P
    alt[11] = z[4] * z[11] % P
    other, JJ = chart(alt, 1)
    assert vals == other and det(JJ) == det(J)


def check_wall(axis, slot, expected):
    z = list(range(1, 28))
    z[slot] = 0
    _, J = chart(z, axis)
    cols = transpose(J)
    normal = kernel(cols[:slot] + cols[slot + 1 :])
    assert dot(normal, cols[slot]) % P
    assert det([row[:slot] + row[slot + 1 :] for row in J[1:]])
    mu = dict(zip(OUT, normal, strict=True))
    gram = [[mu.get(i + j, 0) for j in W] for i in W]
    got = det(J), det(gram), mu[3]
    assert got == expected and all(got)
    print("chart", axis, "zero", slot, "J, Hankel, mu3", got)


if __name__ == "__main__":
    assert (
        parity(
            [
                20,
                3,
                4,
                21,
                0,
                1,
                10,
                22,
                24,
                23,
                25,
                26,
                *range(19, 11, -1),
                8,
                9,
                11,
                2,
                5,
                6,
                7,
            ]
        )
        == 1
    )
    assert parity([*OUT, 30, 29, 28, 27, 26, 25, 23]) == 1
    assert parity([*SLOTS, 4, 2, 1, 0]) == -1
    check_order(list(range(1, 28)))
    check_order([i**2 - 9 * i + 1 for i in range(1, 28)])
    print("Full J14 output and orientation checked at two points.")
    for axis, slot, expected in [
        (0, 4, (899, 435, 742)),
        (0, 5, (942, 571, 998)),
        (0, 6, (905, 591, 734)),
        (0, 11, (604, 174, 594)),
        (1, 4, (127, 465, 81)),
    ]:
        check_wall(axis, slot, expected)
