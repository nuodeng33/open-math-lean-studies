"""Exact identities for the 28-row section and its physical chart."""

from collections import defaultdict

from flint import fmpq_mpoly_ctx as Ring

from ninth28 import check, section

names = [
    "h",
    "b",
    "j",
    "k",
    "v",
    "d1",
    "e1",
    "p1",
    "q1",
    "r1",
    "u1",
    "l1",
    "d2",
    "e2",
    "p2",
    "q2",
    "r2",
    "u2",
    "l2",
    "m",
    "t",
    "f0",
    "f1",
    "f2",
    "f3",
    "f4",
    "f5",
    "g0",
    "g1",
    "g2",
    "g3",
    "g4",
    "g5",
    "r0",
    "s0",
    "A",
    "B",
    "C",
    "mu",
    "D2",
    "D3",
    "D4",
    "D5",
    "a",
    "r",
]
R = Ring.get(names)
zero, one = R.constant(0), R.constant(1)
x = R.gens()
h, b, j, k, v = x[:5]
d1, r1, u1, l1, d2, r2, u2, l2 = (x[i] for i in (5, 9, 10, 11, 12, 16, 17, 18))
m, t = x[19:21]
A, B, C, mu, D2, D3, D4, D5, a, r = x[35:]
ZU = {4: one}
U2 = {2: one}
U = {1: one}
unit = {0: one}


def sub(P, **vals):
    return P.compose(*(vals.get(n, y) for n, y in zip(names, x, strict=True)))


def mul(X, Y, cut=0):
    out = defaultdict(lambda: zero)

    def put(i, j, c):
        if 4 * i + j < cut:
            return
        if j < 4:
            out[4 * i + j] += c
        else:
            put(i, j - 2, c * A)
            put(i, j - 3, c * B)
            put(i, j - 4, c * C)
            put(i + 1, j - 4, c * mu)

    for r, p in X.items():
        for s, q in Y.items():
            if r + s >= cut:
                put(r // 4 + s // 4, r % 4 + s % 4, p * q)
    return out


def add(*terms):
    p = defaultdict(lambda: zero)
    for scalar, f in terms:
        for key, y in f.items():
            p[key] += scalar * y
    return p


def prefix(top):
    y2, y3, y5 = (D2, D3, D5) if top else (zero,) * 3
    d = (y2 - 4 * h) / 3
    e = (y3 - 4 * v) / 3
    w = h * v + (y5 + 3 * d * e - y2 * y3) / 4
    H = {8: one, 6: h, 5: v, 3: w}
    T = {12: one, 10: h + d, 9: v + e, 7: w + h * e + v * d, 6: b, 5: j, 3: k}
    piv = w - h * e - v * d + 2 * d * e
    assert sub(piv, D2=zero, D3=zero, D5=zero) == 77 * h * v / 9
    alpha, beta = (h + 1) / 2, (h - 1) / 2
    third = mul(
        {4: one, 2: alpha, 1: alpha * v - w}, {4: one, 2: beta, 1: w - beta * v}
    )

    def free(X):
        return all(key in (0, 1, 2, 4) or not val for key, val in X.items())

    assert free(add((1, third), (-1, H)))
    b0 = b - h * d * A - v * e + h * h * d * mu
    j0 = j - h * d * B - w * d * mu + h * d * v * mu
    z0 = w * d * A + e * b0 + d * j0 - h * d * mu * w - k
    # r is free. The coefficient outside the old span is z0-r*piv.
    fourth = mul(
        add((1, H), (r, ZU), (b0 + (h - d) * r, U2), (j0 + (v - e) * r, U)),
        {4: one, 2: d, 1: e},
    )
    rem = add((1, fourth), (-r - h * d * mu, H), (-1, T))
    assert rem[3] == z0 - r * piv
    assert free(add((1, rem), (-rem[3], {3: one})))
    return H, T


def products(top):
    H, T = prefix(top)
    old = [T, H, ZU, U2, U, unit]

    def span(i, lo, hi):
        return add(*zip(x[i : i + hi - lo], old[lo:hi], strict=True))

    gamma = m * a

    def arm(i, coef):
        L = add((one, T), (one, span(i, 1, 5)))
        J = span(i + 4, 2, 5)
        V = mul(L, add((one, H), (one, J)))
        O = mul(L, add((one, T), (-x[i], H)))
        N = mul(L, add((coef, T), (1 - x[i] * coef, H), (one, J)))
        assert not any(add((1, N), (-1, V), (-coef, O)).values())
        return N, V, O

    P, W, X = arm(5, a * (1 - t) if top else zero)
    Q, R0, Y = arm(12, -a * t if top else zero)
    F0 = add((m, W), (-m, R0), (one, span(21, 0, 6)))
    G = add((t, P), (1 - t, Q), (one, span(27, 0, 6)))
    assert G[20] == 1 and not G[19] and not any(v for i, v in G.items() if i > 20)
    assert not F0[15] and not any(v for i, v in F0.items() if i > 16)
    Xi = mul(mul(T, T, 15), G, 35)
    xi = (D4 if top else zero) - Xi[40]
    if top:
        F = add((m, P), (-m, Q), (one, span(21, 0, 6)), (gamma * xi, G))
        assert F[24] == gamma and not F[23]
        out = mul(F, G, 35)
        assert [out[i] for i in (44, 43, 42, 41, 40, 39)] == [
            gamma * e for e in (one, zero, D2, D3, D4, D5)
        ]
        high = add((1, Xi), (xi, mul(G, G, 35)))
        assert all(out[i] == gamma * high[i] for i in (38, 37, 35))
        low = mul(F0, G, 31)
        assert not sub(3 * low[31] - v * low[34], h=zero, D2=zero, D3=zero, D5=zero)
        print(
            "Third product, symbolic fourth pivot, both arms, six top slots and three divided rows"
        )
        return
    low = mul(F0, G, 31)
    Omega = add((1 - t, X), (t, Y))
    K = add((1, mul(Omega, G, 31)), (xi, mul(G, G, 31)))
    delta = m * (d1 - d2)
    assert low[36] == delta + m * (r1 - r2)
    assert 3 * low[34] == h * (7 * delta + low[36]) + 3 * m * (u1 - u2)
    assert 3 * low[33] == v * (7 * delta + low[36]) + 3 * m * (l1 - l2)
    assert 9 * low[31] - 3 * h * low[33] - 3 * v * low[34] == h * v * (
        77 * delta + 3 * low[36]
    )
    rbar, ubar, lbar = (t * x[i] + (1 - t) * x[i + 7] for i in (9, 10, 11))
    assert (
        K[38]
        == 3 * b
        + ubar
        - 2 * h * h * A / 3
        - 7 * h * rbar / 3
        - 2 * v * v / 3
        + 32 * h**3 * mu / 27
    )
    assert (
        K[37]
        == 3 * j + lbar - 2 * h * h * B / 3 - 7 * v * rbar / 3 - 8 * h * h * v * mu / 9
    )
    assert K[35] == (
        3 * k
        + 8 * h**3 * B / 27
        - 16 * h * h * v * A / 9
        + h * j
        - 35 * h * v * rbar / 9
        - h * lbar
        + b * v
        + 8 * v**3 / 27
        - v * ubar
        + 32 * h**3 * v * mu / 9
    )
    Jstar = ubar * (2 * lbar - 14 * rbar * v / 3) + v * v * (
        70 * rbar * v / 27 - 7 * lbar / 3
    )
    a0 = 2 * v * v / 9 - ubar / 3
    a1 = 7 * v * rbar / 9 - lbar / 3
    a2 = (v * ubar - a0 * v - 8 * v**3 / 27) / 3
    assert not sub(3 * K[31] - v * K[34] + 2 * Jstar, h=zero, b=a0, j=a1, k=a2)
    print(
        "Three solved leading coefficients, four upper equations, h=0 guard, arbitrary mu,A,B,C"
    )


def differentiate():
    # Exact derivative of every entry with all coordinates and shapes symbolic.
    R0 = Ring.get(["x" + str(i) for i in range(31)])
    x0 = R0.gens()
    unit = R0.constant(1)
    for flat, ordinary in [(True, False), (False, False), (False, True)]:
        abc = [unit * 0] * 3 if ordinary else x0[28:]
        y, J = section(x0, abc, flat, unit, ordinary, True)
        assert y == section(x0, abc, flat, unit, ordinary)
        assert all(
            p.derivative(j) == a
            for p, row in zip(y, J, strict=True)
            for j, a in enumerate(row)
        )
        print(
            "h fixed zero",
            flat,
            "U^4=Z",
            ordinary,
            "Jacobian 28 x 28, terms",
            sum(len(a) for row in J for a in row),
        )


def reconstructed(flat, ordinary):
    # Z,U now live in a polynomial ring. U is the first lex variable.
    R1 = Ring.get(["U", "Z"] + ["x" + str(i) for i in range(31)], ordering="lex")
    U, Z, *x = R1.gens()
    unit = R1.constant(1)
    zero = R1.constant(0)
    mu = unit if ordinary else zero
    A, B, C = abc = [zero] * 3 if ordinary else x[28:]
    rel = U**4 - mu * Z - A * U**2 - B * U - C
    h, delta = (zero, x[0]) if flat else (x[0], -3 * unit / 77)
    v, r, u, l = (x[p] for p in (1, 6, 7, 8))
    b = (
        2 * h * h * A / 3 + 7 * h * r / 3 + 2 * v * v / 3 - u - 32 * h**3 * mu / 27
    ) / 3
    j = (2 * h * h * B / 3 + 7 * v * r / 3 - l + 8 * h * h * v * mu / 9) / 3
    k = (
        -8 * h**3 * B / 27
        + 16 * h * h * v * A / 9
        - h * j
        + 35 * h * v * r / 9
        + h * l
        - b * v
        - 8 * v**3 / 27
        + v * u
        - 32 * h**3 * v * mu / 9
    ) / 3
    H = Z**2 + Z * (h * U**2 + v * U) + 7 * h * v * U**3 / 3
    T = (
        Z**3
        - (h * U**2 + v * U) * Z**2 / 3
        + (b * U**2 + j * U - h * v * U**3 / 3) * Z
        + k * U**3
    )
    basis = T, H, Z, U**2, U, unit

    def lin(i, basis):
        return sum(c * p for c, p in zip(x[i : i + len(basis)], basis, strict=True))

    X = lin(2, basis[1:5])
    Y = lin(6, basis[2:5])
    D = delta * H + lin(9, basis[2:5])
    E = (1 - delta) * Z - (1 + 7 * delta) * (h * U**2 + v * U) / 3
    n, t = x[12:14]

    def arm(f):
        return ((T + X + f * D) * (H + Y + f * E)) % rel

    V1 = arm(n * (1 - t))
    V2 = arm(-n * t)
    F = V1 - V2 + n * lin(14, basis)
    G = t * V1 + (1 - t) * V2 + lin(20, basis)
    low = (F * G + n * (x[26] * T + x[27] * H)) % rel

    def keep(f, accepted):
        return R1.from_dict({e: r for e, r in f.terms() if 4 * e[1] + e[0] in accepted})

    a = (T * T * G) % rel
    a40 = keep(a, [40]) // Z**10
    assert not keep((a - a40 * G * G) % rel, [38, 37, 35])
    x[12] = (1 - 2 * t) * n
    x[13] = t * (1 - t) * n * n
    targets = section(x, abc, flat, unit, ordinary)
    z = Z**9 + sum(
        y * Z ** (i // 4) * U ** (i % 4)
        for i, y in zip([32, *range(30, 4, -1), 3], targets, strict=True)
    )
    assert keep(low, range(5, 37)) + keep(low, [3]) == n * z
    print(
        "Raw arm reconstruction in a lex quotient, h fixed zero",
        flat,
        "U^4=Z",
        ordinary,
    )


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

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    products(True)
    products(False)
    differentiate()

    for flat, ordinary in [(True, False), (False, False), (False, True)]:
        reconstructed(flat, ordinary)
    isflat, steps, ratio, gap = check([0] * 4 + START, True)
    assert not isflat and gap > 0
    print(
        "Ordinary U^4=Z, z=1: inclusion x 1e9 <=",
        ratio,
        "minimum guard x 1e9 >=",
        gap * 10**9 // 2**100,
    )
    print("PASS")
