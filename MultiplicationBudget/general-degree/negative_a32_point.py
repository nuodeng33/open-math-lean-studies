"""Eight regular solutions at a third-layer target, checked in the full A chart."""

from flint import arb, arb_mat, arb_poly, ctx

SEEDS = [
    [
        -1268335963478,
        -396769853327,
        -5297623876856,
        -1852393153866,
        2359459321384,
        -2897307953509,
        246312716327,
    ],
    [
        -11894918246703,
        -4985219880394,
        -7881688454954,
        -16819578440753,
        4337689798518,
        2261379740945,
        1520840008516,
    ],
    [
        -716168700133,
        2099507367316,
        -28951991937373,
        -10608661171600,
        116338066400786,
        -155654407034314,
        16065493790480,
    ],
    [
        -35901258358795,
        -8799198101594,
        -10820558051843,
        -74264414797595,
        2911949251599,
        6967565225908,
        1527805564499,
    ],
    [
        -2483875271997,
        -1401998731204,
        12359745194989,
        7100517196292,
        -266835089461962,
        -170053498093281,
        14223544134578,
    ],
    [
        2345235649611,
        2034634348854,
        -16487674996023,
        17709258199871,
        746541758936390,
        -828004045172074,
        17880219761870,
    ],
    [
        88695362356,
        4899089280984,
        -23363341855968,
        30567703496761,
        323470786280795,
        143947297076780,
        25089569077343,
    ],
    [
        2755471449151,
        -1621261030412,
        18395570092527,
        -11344706482306,
        -151689360842779,
        57436035769059,
        13288402310492,
    ],
]


def put(**pairs):
    return [pairs.get("x" + str(i), 0) for i in range(33)]


def basis(data):
    return [data.get(i, 0) for i in range(33)]


def mul(x, y):
    out = [0] * 33
    for i, u in enumerate(x):
        if type(u) is int and u == 0:
            continue
        for j, v in enumerate(y[: 33 - i]):
            if i % 4 + j % 4 < 4 and not (type(v) is int and v == 0):
                out[i + j] += u * v
    return out


def add(*terms):
    return [sum(c * x[i] for c, x in terms) for i in range(33)]


def div(x, y, k):
    a = x.copy()
    q = [0] * 33
    for i in range(32, k - 1, -1):
        z = q[i - k] = a[i]
        for j in range(k + 1):
            if i % 4 + j % 4 < 4:
                a[i - k + j] -= z * y[j]
    return q, a


def target(t):
    return put(x32=1, x27=3, x23=-t, x19=100 * t * t, x15=t**3, x7=t**5, x3=t**6)


def reduced(z, read=False):
    j, g, f, w, d, u, t = z
    y = target(t)
    S = put(x16=1, x11=arb(3) * arb("0.5"), x7=-t * arb("0.5"), x3=50 * t * t)
    e = put(x4=1, x1=-f, x2=-d)
    D, _ = div(S, e, 4)
    Z, b = div(S, mul(e, e), 8)
    _, T = div(S, mul(e, mul(e, e)), 12)
    for i in (0, 1, 2, 4):
        D[i] = Z[i] = 0
    L = -j * T[11] - (b[7] + y[15]) * arb("0.5")
    h = L - f * u - d * w
    n = L - 4 * f * u - 4 * d * w
    R = put(x6=u, x5=w, x3=h)
    P = add((1, D), (j, Z), (1, R))
    Q, rem = div(mul(P, P), S, 16)
    N = add(
        (1, P),
        (g, e),
        (1, put(x2=(d - rem[14]) * arb("0.5"), x1=(f - rem[13]) * arb("0.5"))),
    )
    M = add((1, S), (arb(1) * arb("0.5"), Q), (1, put(x0=g - arb(1) / 8)))
    r = add((1, y), (-1, mul(M, M)), (1, mul(N, N)))
    pi = add((1, r), (-r[12], D))
    tail = add((1, pi), (-pi[8], Z), (-r[12], R))
    a, b, c = tail[6], tail[5], tail[3] - 3 * f * tail[6] - 3 * d * tail[5]
    if not read:
        return [
            pi[9],
            pi[10],
            w * a - u * b,
            r[11],
            2 * w * a - n * (pi[8] - j * r[12]),
            pi[7],
            w * c - n * b,
        ]
    assert not any(0 in x for x in (f, u, w, n)) and t > 0
    la = n / (2 * u * w)
    X = add((1, Z), (la, R))
    omega = D[8] + j - 1 / la
    T0 = add((1, D), (-D[8], Z), (-omega * la, R))
    E = add((1, T0), (omega, X))
    free = add((1, M), (-1, mul(E, e)), (omega - D[8], T0))
    return (
        [X[i] for i in (6, 5, 3)]
        + [T0[i] for i in (10, 9, 6, 5, 3)]
        + [-d, -f, omega, D[8] - omega]
        + [free[i] for i in MOVABLE]
        + [1, D[8] + j, N[4], N[2], N[1], r[12], r[8]]
    )


MOVABLE = (8, 6, 5, 4, 3, 2, 1, 0)
ACTIVE = (3, *range(5, 31))


def full(z):
    assert len(z) == 27
    c6, c5, c3, d10, d9, d6, d5, d3, a, b, omega, alpha = z[:12]
    L, M = d10 - c6, d9 - c5
    X = put(x8=1, x6=c6, x5=c5, x3=c3)
    T = put(x12=1, x10=d10, x9=d9, x7=c3 + c6 * M + c5 * L, x6=d6, x5=d5, x3=d3)

    def guard(k, q):
        return c3 - c6 * q - c5 * k + 2 * k * q

    p = mul(add((1, T), (omega, X)), put(x4=1, x2=a, x1=b))
    mean = add(
        (1, p), (alpha, T), (1, basis(dict(zip(MOVABLE, z[12:20], strict=True))))
    )
    q0, q1, x4, x2, x1, r12, r8 = z[20:]
    dif = add((q0, T), (q1, X), (1, put(x4=x4, x2=x2, x1=x1)))
    Y = add((1, mul(mean, mean)), (-1, mul(dif, dif)), (r12, T), (r8, X))
    return [Y[i] for i in ACTIVE] + [guard(a, b), guard(L, M)]


def derivative(f, x):
    n = len(x)
    cols = []
    for i in range(n):
        inp = [arb_poly([z, int(i == j)]) for j, z in enumerate(x)]
        vals = f(inp)[:n]
        cols.append([u[1] if isinstance(u, arb_poly) else arb(0) for u in vals])
    return arb_mat(cols).transpose()


def norm(M):
    return max(sum(abs(v) for v in row) for row in M.tolist())


def verify(seed):
    x = [arb(i) / 10**13 for i in seed]
    for _ in range(7):
        f = arb_mat(7, 1, reduced(x))
        dx = derivative(reduced, x).solve(f)
        x = [(y - d).mid() for y, d in zip(x, dx.entries(), strict=True)]
    t = x[-1]
    y = arb_mat(27, 1, [target(t)[i] for i in ACTIVE])
    z = [arb(q).mid() for q in reduced(x, True)]
    r = arb((1, -100))
    I = arb_mat([[int(i == j) for j in range(27)] for i in range(27)])
    B = derivative(full, z).inv().mid()
    assert 0 not in B.det()
    err = B * (arb_mat(27, 1, full(z)[:27]) - y)
    assert norm(err) < r / 4
    box = [u + arb(0, r) for u in z]
    run = full(box)
    assert 0 not in run[-2] and 0 not in run[-1]
    assert norm(I - B * derivative(full, box)) < arb(1) / 4
    # The slot 12 of the half-difference in the original basis.
    a = box[20] / t
    assert a > 0 and 0 not in box[1]
    return a


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    ctx.prec = 400
    scales = []
    for i, seed in enumerate(SEEDS):
        scale = verify(seed)
        assert all(not scale.overlaps(q) for q in scales)
        print(
            "box", i, "positive half-difference coefficient", scale.str(12), flush=True
        )
        scales.append(scale)
    print("PASS: 8 disjoint regular solutions of the 27 original A equations")
