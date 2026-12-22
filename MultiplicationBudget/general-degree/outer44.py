"""Integrality checks for the 32 exterior roots and ordinary polar shapes at degree 44."""

from itertools import combinations

from flint import fmpq
from flint import fmpq_poly as Poly


def x(i):
    return Poly([0] * i + [1])


def cubic_div(P, H):
    return divmod(P, H)[1][7]


def reduce(P, terms):
    answer = []
    for q in terms:
        a = P[q.degree()]
        P -= q * a
        answer.append(a)
    return answer, P


def trial(params):
    l, m, u, v, c, t, k, d, w, A, B, C, D, E, F, G, J = [fmpq(j) for j in params]
    h = u * v / 2
    L = x(4) + l * x(2) + m * x(1)
    g = L + u * x(2) / 2 + v * x(1) / 2 + k
    H = g * g + c * L + u * t * x(2) + v * (c - t) * x(1) - k * k
    T = H * L
    f = g * (L + d) - u * (c - t) * x(2) - v * t * x(1) + w
    assert H[3] - H[6] * m - H[5] * l + 2 * l * m == h
    V = [T, H, L, x(2), x(1), x(0)]
    assert reduce(f * g, V)[1] == 0
    P = (
        x(16)
        + A * x(12)
        + B * x(8)
        + C * x(6)
        + D * x(5)
        + E * x(4)
        + F * x(2)
        + G * x(1)
        + J
    )
    high = [
        T**2,
        T * H,
        H**2,
        T * x(2),
        T * x(1),
        T,
        H * x(3),
        H * x(2),
        H * x(1),
        H,
        L * x(2),
        L * x(1),
        L,
        x(3),
        x(2),
        x(1),
        x(0),
    ]
    for j in (23, 22, 21, 19, 18, 17, 15):
        W = f * P - T**2
        W -= W[20] * T * H
        P -= W[j] * x(j - 8)
    P -= cubic_div(g * P, H) * x(3)
    assert P[15] == 0 and cubic_div(g * P, H) == 0
    r = cubic_div(f * P, H)

    def classes(C):
        a, residual = reduce(C, high)
        assert residual == 0
        b = -a[6] / h
        return [a[1], b, a[3] + u * b, a[4] + v * b], [
            a[2] - b,
            a[7] + b * (H[2] - m * m - (H[4] - l * l - u) * l),
            a[8] + b * (H[1] - (H[4] - l * l - u) * m),
            a[10],
            a[11],
            a[13],
        ]

    A0, M = classes(f * P - r * x(7))
    R, N = classes(g * P - r * x(3))
    assert R[0] == 1 and R[2] - u * R[1] == u * (c - t) and R[3] - v * R[1] == v * t
    assert R[1] == -c
    return P, A0, M, R, N, r


def verify_packets():
    # For an eight-step orbit compute the first two elementary symmetric sums.
    def cyclic_sum(a, n):
        return [
            sum((1 if j % n == i else -1 if j % n == i + n // 2 else 0) for j in a)
            for i in range(n // 2)
        ]

    filt = []
    for I in combinations(range(8), 4):
        if any(cyclic_sum(I, 8)):
            continue
        if any(cyclic_sum([a + b for a, b in combinations(I, 2)], 8)):
            continue
        filt.append(I)
    assert filt == [(0, 2, 4, 6), (1, 3, 5, 7)]
    print("two zero harmonics select exactly the two alternating subsets")


def check():
    verify_packets()

    def delta(B, u, v):
        _, a, M, R, N, _ = B
        return [
            2 * a[0] * (v * a[2] - u * a[3]) - 4 * (v * M[1] - u * M[2]),
            2 * (v * a[2] - u * a[3])
            + 2 * a[0] * (v * R[2] - u * R[3])
            - 4 * (v * N[1] - u * N[2]),
        ]

    for i in range(1, 39):
        q = [(i * i * 3 + j * 17 + i * j * j) % 47 - 20 for j in range(17)]
        q[2] = q[2] or 1
        q[3] = q[3] or 1
        u, v = q[2], q[3]
        base = trial(q)
        for j in [11, 14, 15]:
            b = q.copy()
            b[j] += 1
            cur = trial(b)
            assert (
                cur[1][0] == base[1][0]
                and cur[2][0] == base[2][0]
                and cur[3] == base[3]
                and cur[4][0] == base[4][0]
            )
            da, db = [
                a - b for a, b in zip(delta(cur, u, v), delta(base, u, v), strict=True)
            ]
            if j == 11:
                assert db == -2 * v
            else:
                assert not db and da == (-4 * v if j == 14 else 4 * u)
                dn = [a - b for a, b in zip(cur[4], base[4], strict=True)]
                assert dn == ([0, 0, 0, 1, 0, v] if j == 14 else [0, 0, 0, 0, 1, u])
                assert cur[1] == base[1]
    print("38 rational shape tests and 114 variations passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
