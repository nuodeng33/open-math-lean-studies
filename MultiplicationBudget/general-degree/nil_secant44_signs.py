"""Verify the orientation of the nine coordinate crossings by real balls."""

from flint import arb, arb_mat, arb_poly, ctx, fmpq, fmpq_mat, fmpq_poly

ctx.prec = 640
t = arb_poly([0, 1])
U = t**32
V = U**2
W = U**3
zero = arb(0)


def root():
    def P(x):
        return (
            (680721670359 * x + 1359830515616) * x + 5253507176144
        ) * x + 10819851230864

    lo, hi = fmpq(-53, 26), fmpq(-55, 27)
    for _ in range(600):
        mid = (lo + hi) / 2
        if P(mid) < 0:
            lo = mid
        else:
            hi = mid
    assert P(lo) < 0 < P(hi)
    return arb((lo + hi) / 2, (hi - lo) / 2)


def shape():
    x = fmpq_poly([0, 1])
    G = x**5 - 2 * x**4 + 2 * x**3 + x - 1
    F, R = divmod(x**11, G)
    r, s = R[3], R[2]
    columns = [G * x**i for i in range(6)] + [F * x**i for i in range(4)] + [r * x]
    A = fmpq_mat(
        [[g[i] for g in columns] for i in range(1, 11)]
        + [[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -2]]
    )

    def solve(g, z):
        b = A.solve(fmpq_mat(11, 1, [g[i] for i in range(1, 11)] + [z])).entries()
        return fmpq_poly(b[:6]), fmpq_poly(b[6:10]), b[-1]

    h = fmpq(-1, 3)
    F1, G1, j = solve(2 * h * F * x**4 - r * h * x**2 - s * x, -4 * h)
    G1 -= 2 * h * x**4
    F2, G2, m = solve(-F1 * G1, h * h)
    common = list(map(arb, [1, h, j, 1, h, j + m, fmpq(10, 3), 1, -2, r, s]))

    def full(a, b, c):
        return arb_poly(a) + arb_poly(b) * U + arb_poly(b + c) * V

    return common, full(F, F1, F2), full(G, G1, G2)


def prefix(s):
    k, h, j, n, i, v, g, ell, *_ = s
    H = t**2 + k * t * U + n * t * V + g * W
    T = (
        t**3
        + (h * t**2 + j * t) * U
        + (i * t**2 + v * t) * V
        + ((g + n * h + k * i - 2 * k * n) * t + ell) * W
    )
    return H, T


def value(s, l, v):
    x, y, d, k1, e1, k2, e2, a, b, c, p, u, w = l
    H, T = prefix(s)
    N = H + y * t + k1 * U + k2 * V
    C = 2 * T + d * t + e1 * U + e2 * V
    return (
        x * N**2
        + N * C * (arb(1) / 2)
        + v * C**2 * (arb(1) / 4)
        + a * T
        + b * H
        + c * t
        + p
        + u * U
        + w * V
    )


def derivative(fn, z):
    M = []
    for i in range(len(z)):

        def val(d, i=i):
            x = z.copy()
            x[i] = x[i] + d
            return fn(x)

        M.append(
            [
                (a - 8 * b + 8 * c - d) / 12
                for a, b, c, d in zip(*(val(j) for j in (-2, -1, 1, 2)), strict=True)
            ]
        )
    return arb_mat(M).transpose()


def low(F):
    return [F[i] for i in range(5)] + [F[32 * j + i] for j in (1, 2) for i in range(4)]


def enclosure(A, bits):
    n = A.nrows()
    B = A.inv().mid()
    E = B * A
    assert all(
        sum(abs(z) for z in B.entries()[i * n : (i + 1) * n]) < 2**90 for i in range(n)
    )
    assert all(
        sum(abs(E[i, j] - int(i == j)) for j in range(n)) < arb(2) ** (-bits - 92)
        for i in range(n)
    )
    return arb_mat(n, n, [arb(t, fmpq(1, 2**bits)) for t in B.entries()])


def contact():
    S, F, G = shape()
    Y = root()

    def solve(d):
        z = [-2 - Y, Y, d] + [zero] * 10

        def r():
            return G - value(S, z, zero)

        for i in range(4):
            z[7 + i] = r()[3 - i]
        for j in (1, 2):
            z[1 + 2 * j] = r()[32 * j + 3]
            z[2 + 2 * j] = 2 * r()[32 * j + 2]
            z[10 + j] = r()[32 * j]
        return z, r()[65] - r()[33]

    h = solve(zero)[1]
    d = -h / (solve(arb(1))[1] - h)
    l, _ = solve(d)
    assert all(z.contains(0) for z in low(G - value(S, l, 0)))
    A = derivative(lambda y: low(value(S, y, 0)), l)
    right = low(F - 2 * G - value(S, l, 1) + value(S, l, 0))
    m = (enclosure(A, 400) * arb_mat(13, 1, right)).entries()
    return S + l + m + [zero, zero]


def raw_output(vec):
    # Interpolate the four coefficients in v using direct evaluations.
    s = vec[:11]

    def f(v):
        z = [a + v * b for a, b in zip(vec[11:24], vec[24:37], strict=True)]
        return value(s, z, v)

    a, b, c, d = map(f, (0, 1, -1, 2))
    G2 = (b + c - 2 * a) * (arb(1) / 2)
    G3 = (d - 3 * b + 3 * a - c) * (arb(1) / 6)
    G1 = (b - c) * (arb(1) / 2) - G3
    sig, pi = vec[37:]
    G = a - pi * G2 - sig * pi * G3
    F = G1 + sig * G2 + (sig * sig - pi) * G3 - s[8] * G
    H, T = prefix(s)
    return F * G + s[9] * T + s[10] * H


def output(vec):
    out = raw_output(vec)
    return [out[32 * (i % 4) + i // 4] for i in range(3, 43) if i != 4]


def signs(seq):
    assert all(t > 0 or t < 0 for t in seq)
    return "".join("+" if t > 0 else "-" for t in seq)


def run():
    vec = contact()
    M = derivative(output, vec)
    inv = enclosure(M, 140)
    ids = [i for i in range(3, 43) if i != 4]
    values = output(vec)
    for j, r in zip(ids, values, strict=True):
        if j % 4 != 3:
            assert r.contains(0)
        if j == 39:
            assert r.contains(4)
    vs = [values[ids.index(4 * i + 3)] for i in range(9)]
    ps = [inv[38, ids.index(4 * i + 3)] for i in range(9)]
    assert signs(vs) == "+---+---+" and signs(ps) == "---+---++"
    print("Cubic signs", signs(vs), "pi derivative signs", signs(ps))
    raw = raw_output(vec)
    ds = []
    for dz, du in [(0, 2), (0, 1), (0, 0), (1, 0)]:
        # The changing table is U^4=A U^2+B U+C+mu t.
        ds.append(
            -sum(
                inv[38, j] * raw[32 * (4 + n % 4 - du) + (n // 4 - dz)]
                for j, n in enumerate(ids)
                if n % 4 >= du and n // 4 >= dz
            )
        )
    print("d pi with respect to A B C mu", signs(ds), [x.str(9) for x in ds])
    assert signs(ds) == "+--+"
    cstar = ds[3] / ds[2]
    assert fmpq(-200803, 100000) < cstar < fmpq(-200802, 100000)

    def reduced(y, n, m):
        i, j = divmod(n, 4)
        if m == 0:
            return y[32 * j + i]
        if m == 1:
            a = 32 * (j + 4) + i
            return (y[a - 1] if i else zero) - cstar * y[a]
        assert m == 2
        a = 32 * (j + 8) + i
        return (
            (y[a - 2] if i >= 2 else zero)
            - 2 * cstar * (y[a - 1] if i else zero)
            + cstar * cstar * y[a]
        )

    def lift(rhs):
        return (inv * arb_mat(39, 1, [-v for v in rhs])).entries()

    v1 = lift([reduced(raw, n, 1) for n in ids])
    assert v1[38].contains(0)
    offsets = list(range(-7, 8))
    vand = fmpq_mat([[fmpq(u) ** j for j in range(15)] for u in offsets]).inv()
    step = arb(2) ** -50
    pol = [
        raw_output([a + step * u * b for a, b in zip(vec, v1, strict=True)])
        for u in offsets
    ]

    def jet(order):
        return sum(
            ((arb(vand[order, i]) / step**order) * Y for i, Y in enumerate(pol)),
            arb_poly(),
        )

    Y1, Y2 = jet(1), jet(2)
    assert all((reduced(Y1, n, 0) + reduced(raw, n, 1)).contains(0) for n in ids)
    v2 = lift([reduced(Y2, n, 0) + reduced(Y1, n, 1) + reduced(raw, n, 2) for n in ids])
    discr = v1[37] ** 2 - 4 * v2[38]
    assert 6 * 10**16 < v2[38] < 7 * 10**16 and -3 * 10**17 < discr < -2 * 10**17
    print(
        "threshold",
        cstar.str(18),
        "sigma_1",
        v1[37].str(13),
        "pi_2",
        v2[38].str(13),
        "discriminant_2",
        discr.str(13),
    )
    for i, (v, q) in enumerate(zip(vs, ps, strict=True)):
        print(i, v.str(9), q.str(9))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    run()
    print("PASS")
