"""Physical quotient identities and a separate regular inverse at U^4 = Z.

Use Python 3.10+ and python-flint. No compiled verifier or seed files needed.
"""

from math import comb
from random import Random

from flint import arb, arb_mat, arb_poly, ctx
from flint import fmpq as Q
from flint import fmpq_poly as Poly

START = [
    90052895393195,
    25750239859056,
    4339412623168,
    31295359411880,
    47143999112174,
    21176706020785,
    21209470365317,
    66020248423492,
    -24072425633467,
    -244609376755735,
    84922494461613,
    143419901907163,
    1699756394671,
    9006759908692,
    18300176538269,
    -15948919853673,
    274775946607316,
    -24212527323393,
    86286132385654,
    -20003665722275,
    37701008918539,
    -37179949730586,
    -826293658848,
    -72433910760155,
    33299919806826,
    42588990355239,
    68764221676739,
    40341996631290,
    51721010993380,
    18263754154807,
    53926534309223,
    98870515551121,
    26267723441472,
    55134628413581,
    -33813894523801,
]
LOW = [i for i in range(36, 2, -1) if i not in (35, 4)]
HIGH = (38, 37, 35)
N = 35


def prefix(x, Z, U, top):
    h, b, j, k, v = x[:5]
    D2, D3, D5 = top
    d = (D2 - 4 * h) / 3
    e = (D3 - 4 * v) / 3
    w = h * v + (D5 + 3 * d * e - D2 * D3) / 4
    H = Z**2 + Z * (h * U**2 + v * U) + w * U**3
    T = (
        Z**3
        + Z**2 * ((h + d) * U**2 + (v + e) * U)
        + Z * ((w + h * e + v * d) * U**3 + b * U**2 + j * U)
        + k * U**3
    )
    return H, T, d, e, w


def terms(x, Z, U, H, T):
    def arm(i):
        S = x[i] * H + x[i + 1] * Z + x[i + 2] * U**2 + x[i + 3] * U
        R = x[i + 4] * Z + x[i + 5] * U**2 + x[i + 6] * U
        return S, R, x[i]

    def old(i):
        return (
            x[i] * T
            + x[i + 1] * H
            + x[i + 2] * Z
            + x[i + 3] * U**2
            + x[i + 4] * U
            + x[i + 5]
        )

    return arm(5), arm(12), old(21), old(27)


def limit(x):
    U = arb_poly([0, 1])
    Z = U**4
    H, T, *_ = prefix(x, Z, U, (0, 0, 0))
    (S1, R1, _), (S2, R2, _), A, B = terms(x, Z, U, H, T)
    V = (T + S1) * (H + R1)
    W = (T + S2) * (H + R2)
    F = x[19] * (V - W) + A
    G = x[20] * V + (1 - x[20]) * W + B
    Y = F * G + x[33] * T + x[34] * H - Z**9 - U**3
    K = T * T * G
    K = K - K[40] * G * G
    return [K[i] for i in HIGH] + [Y[i] for i in LOW]


def derivative(x):
    # Coordinate degree <= 8. Interpolate at 0 and +/-1,...,+/-4.
    columns = []
    for j in range(N):
        v = [arb(0)] * N
        for k in (1, 2, 3, 4):
            a = x.copy()
            b = x.copy()
            a[j] += k
            b[j] -= k
            c = Q((-1) ** (k + 1) * comb(8, 4 - k), k * comb(8, 4))
            v = [r + c * (s - t) for r, s, t in zip(v, limit(a), limit(b), strict=True)]
        columns.append(v)
    return arb_mat(columns).transpose()


def regular():
    ctx.prec = 280
    x = [arb(n) / 10**14 for n in START]
    for _ in range(3):
        step = derivative(x).solve(arb_mat(N, 1, limit(x)))
        x = [(y - step[i, 0]).mid() for i, y in enumerate(x)]
    B = derivative(x).inv().mid()
    t = arb(2) ** -128
    box = [y + arb(0, t) for y in x]
    assert min(abs(box[i]) for i in (0, 4, 19)) > arb(1) / 10
    R = B * arb_mat(N, 1, limit(x))
    M = B * derivative(box)
    for i in range(N):
        assert abs(R[i, 0]) < t / 4
        assert sum(abs(M[i, j] - int(i == j)) for j in range(N)) < arb(1) / 4
    print("U^4 = Z, Z^9 + U^3: radius 2^-128, residual < r/4, derivative norm < 1/4")
    print("|h|, |v|, |m| all > 1/10 on the certified box")


def physical():
    # These checks use ordinary univariate polynomials throughout.
    rng = Random(712449)

    def rand():
        return Q(rng.choice((-7, -5, -3, -1, 1, 3, 5, 7)), 8)

    U = Poly([0, 1])

    def free(p):
        return p.degree() <= 4 and p[3] == 0

    count = 0
    for _ in range(30):
        A, B, C = rand(), rand(), rand()
        for mu in (abs(rand()), -abs(rand())):
            Z = (U**4 - A * U**2 - B * U - C) / mu

            def slot(p, i, Z=Z):
                for _ in range(i // 4):
                    p = p // Z
                return (p % Z)[i % 4]

            for top in [(0, 0, 0), (rand(), rand(), rand())]:
                x = [rand() for _ in range(N)]
                h, b, j, k, v = x[:5]
                H, T, d, e, w = prefix(x, Z, U, top)
                alpha = (h + 1) / 2
                beta = (h - 1) / 2
                gate3 = (Z + alpha * U**2 + (alpha * v - w) * U) * (
                    Z + beta * U**2 + (w - beta * v) * U
                )
                assert free(gate3 - H)
                guard = w - h * e - v * d + 2 * d * e
                assert guard
                b0 = b - h * d * A - v * e + h * h * d * mu
                j0 = j - h * d * B - w * d * mu + h * d * v * mu
                r0 = (w * d * A + e * b0 + d * j0 - h * d * mu * w - k) / guard
                gate4 = (
                    H + r0 * Z + (b0 + (h - d) * r0) * U**2 + (j0 + (v - e) * r0) * U
                ) * (Z + d * U**2 + e * U)
                assert free(gate4 - (r0 + h * d * mu) * H - T)
                one, two, E, F0 = terms(x, Z, U, H, T)

                def arm(A0, tau, T=T, H=H):
                    S, R, di = A0
                    return (T + S) * (tau * T + (1 - di * tau) * H + R)

                m, t = x[19:21]
                for a in (abs(rand()), -abs(rand())):
                    target40 = rand()
                    V = arm(one, (1 - t) * a / m)
                    W = arm(two, -t * a / m)
                    G = t * V + (1 - t) * W + F0
                    K = T * T * G
                    xi = target40 - slot(K, 40)
                    F = m * (V - W) + E + a * xi * G
                    Y = F * G + x[33] * T + x[34] * H
                    assert Y.degree() == 44
                    assert [slot(Y, i) / a for i in (44, 43, 42, 41, 39, 40)] == [
                        1,
                        0,
                        *top,
                        target40,
                    ]
                    assert all(slot(Y, i) == a * slot(K + xi * G**2, i) for i in HIGH)
                    assert slot(G, 20) == 1 and G.degree() == 20
                    assert slot(F, 24) == a and F.degree() == 24
                    count += 1
    print(count, "physical identities at both signs of mu and of the leading scalar")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    physical()
    regular()
