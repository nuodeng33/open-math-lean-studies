"""Two label changes over a general complex wall in history 39."""

if not __debug__:
    raise RuntimeError("enable assertions")
from critical_39 import a, fl, slots
from critical_39 import prime as p


def mat(rows):
    return fl.nmod_mat(rows, p)


def pol(v):
    return fl.nmod_poly(v, p)


X = pol([0, 1])


def lin(z, i, V):
    return sum(x * int(z[j]) for j, x in enumerate(V, i))


def chart(z, kind):
    d, e, u, v, b6, w, b5, b3 = z[:8]
    H = X**8 + u * X**6 + v * X**5 + w * X**3
    T = (
        X**12
        + (u + d) * X**10
        + (v + e) * X**9
        + (w + u * e + v * d) * X**7
        + b6 * X**6
        + b5 * X**5
        + b3 * X**3
    )
    E = [H, X**4, X**2, X]
    V = [T, *E, X**0]
    M = T + lin(z, 8, E)
    R = H + lin(z, 12, E[1:])
    N = lin(z, 15, E)
    K = lin(z, 19, E)
    if kind == 0:
        A = M * M - N * N + z[23] * (R * R - K * K)
        B = M * R - N * K
        l = 1
    else:
        K = lin(z, 19, E[:3])
        Y = M + z[22] * R
        A = M * M - 2 * X * K - z[23] * K * K
        l = 2 * z[22] % p
        B = ((Y * Y - N * N) - A) * pow(l, -1, p)
    F = A + z[24] * l * B + lin(z, 25, V)
    G = B + lin(z, 31, V)
    Y = F * G + lin(z, 37, V)
    D = T + lin(z, 43, V[1:])
    Z = Y * D + lin(z, 48, [A, B, H])
    return Z, l, V, D, F, G, A, B


def vand(n):
    return mat([[pow(i, j, p) for j in range(n)] for i in range(n)]).inv()


def col(v):
    return mat([[int(x)] for x in v])


inv = vand(16)
inv31 = vand(31)


def coefficient(poly):
    return [int(poly[i]) for i in slots]


def scaled(z, kind):
    out = chart(z, kind)
    return out[0] * out[1]


def show(kind):
    z = a.copy()
    z[23] = 0
    Z, l, V, D, F, G, A, B = chart(z, kind)
    deriv = []
    for j in range(51):
        pts = []
        for t in range(16):
            q = z.copy()
            q[j] += t
            pts.append(scaled(q, kind))
        d = sum(int(inv[1, k]) * u for k, u in enumerate(pts))
        deriv.append(
            coefficient((d - (2 * Z if kind and j == 22 else 0)) * pow(l, -1, p))
        )
    J = mat(deriv).transpose()
    R = J.inv()
    print("kind,det,k3", kind, J.det(), R[23, 0])
    K = mat([R.tolist()[23], *R.tolist()[:8]])
    k = [int(x / R[23, 0]) for x in R.tolist()[23]]
    assert all(k)
    k5, k6, k8 = [k[slots.index(i)] for i in [5, 6, 8]]
    rank3 = mat([[int(R[j, slots.index(i)]) for i in [6, 5, 3]] for j in [23, 2, 3]])
    assert rank3.det()
    print("low det", rank3.det())
    a1, b1, c1 = map(int, [Z[54], Z[53], Z[51]])
    a0 = 9 * pow(4, -1, p) % p
    b0 = (k6 - b1 * pow(4, -1, p)) % p
    c0 = (k5 - a1 * pow(4, -1, p)) % p
    d0 = (k8 + c1 * pow(5, -1, p) - 3 * a1 * b1 * pow(20, -1, p)) % p
    assert (a0 * d0 - b0 * c0) % p
    print("conic", a0, b0, c0, d0, (a0 * d0 - b0 * c0) % p)

    def test(t):
        b = (c0 + a0 * t) % p
        x = t * b % p
        y = -(d0 + b0 * t) % p
        w = -(k8 * b + k6 * x + k5 * y) % p
        P = w * X**3 + y * X**5 + x * X**6 + b * X**8
        v = (R * col(coefficient(P))).entries()
        assert not v[23]

        def curv(r, j):
            pts = []
            for s in range(31):
                q = [
                    (aa + s * int(bb) + s * s * int(cc)) % p
                    for aa, bb, cc in zip(z, v, r)
                ]
                pts.append(scaled(q, kind) - (Z + s * P) * (2 * q[22] if kind else 1))
            e = sum(int(inv31[j, i]) * u for i, u in enumerate(pts)) * pow(l, -1, p)
            return (R * col(coefficient(-e))).entries()

        r = curv([0] * 51, 2)
        s = curv(r, 3)
        return [int(r[23]), int(s[23])]

    tmp = vand(7) * mat([test(t) for t in range(7)])
    f, g = [pol(row) for row in tmp.transpose().tolist()]
    assert f.degree() == 4 and g.degree() == 6 and f.gcd(g) == X - z[2]
    print("oct", f, g, f.gcd(g), z[2])

    def tests(vectors):
        return K * mat([[int(x[i]) for x in vectors] for i in slots])

    def stack(ms):
        return mat([row for q in ms for row in q.tolist()])

    H = V[1]
    B2 = [x * y for i, x in enumerate(V) for y in V[i:]]
    D0 = D - z[47]
    d = stack([tests([v * x for x in V[1:-1]]) for v in V])
    assert d.rank() == 4 and not tests([D * v for v in V]).rank()
    print("D rank", d.rank())
    N = tests([Z // (D0 + i) for i in range(4)]) * vand(4).transpose()
    pols = [pol(row) for row in N.tolist()]
    assert pols[0].degree() == pols[1].degree() == 2
    assert pols[0].gcd(pols[1]) == X - z[47]
    assert all(not w(z[47]) for w in pols)
    print("scalar", pols[0], pols[1], pols[0].gcd(pols[1]), z[47])

    terminal = stack([tests(B2), *[tests([D * v * w for w in B2]) for v in V]])
    last = mat([coefficient(w) for w in [*[D * u for u in V], A, B, H]])
    assert terminal.rank() == 14 and last.rank() == 9
    assert not tests([F, G, *[D * v * w for v in V for w in (F, G)]]).rank()
    print("terminal and last ranks", terminal.rank(), last.rank())
    mark(z, kind)


def mark(z, kind):
    d, e, u, v, t6, w, t5, t3 = z[:8]
    U, V, h = u - 2 * d, v - 2 * e, w - u * e - v * d + 2 * d * e
    assert h % p and U % p and V % p and (U * V - 2 * h) % p
    low = mat([[d - u, 1, 0], [e - v, 0, 1], [-w, e, d]])
    H = X**8 + u * X**6 + v * X**5 + w * X**3
    L = X**4 + d * X**2 + e * X
    part = H * L - u * H
    b4, b2, b1 = map(
        int,
        low.solve(
            col([t6 - int(part[6]), t5 - int(part[5]), t3 - int(part[3])])
        ).entries(),
    )

    def convert(q):
        a, b, c, k = q
        b -= a * b4
        return [a, b, c - a * b2 - b * d, k - a * b1 - b * e]

    def square(q):
        a, b, c, k = q
        return [
            a * a,
            2 * a * c,
            2 * a * k,
            2 * b * c - U * b * b,
            2 * b * k - V * b * b,
            2 * c * k - h * b * b,
        ]

    N = convert(z[15:19])
    K = convert(z[19:22] + [0 if kind else z[22]])
    R = convert([1, *z[12:15]])
    if kind:
        l = 2 * z[22]
        a, b, c, k = K
        assert a % p
        q0 = [0, 0, 8 * a, 0, 8 * b, 8 * c]
        q1 = [(4 * x - y) * pow(l, -1, p) for x, y in zip(square(N), q0)]
    else:
        l = 0
        q0 = [4 * x for x in square(N)]
        q1 = [
            2 * (x - y - z)
            for x, y, z in zip(
                square([u + v for u, v in zip(N, K)]), square(N), square(K)
            )
        ]
    P, a, b, c, k, e = [
        pol([i % p, (j - l * m) % p, m % p]) for i, j, m in zip(q0, q1, square(R))
    ]
    guard = V * a - U * b
    Z = V * c - U * k
    W = b * c - a * k
    f = P * Z**2 - W * guard
    g = (2 * P * e - a * b) * guard + 2 * h * P * W
    assert f.degree() == g.degree() == 5 and f.gcd(g) == X * (X - l)
    assert P(l % p) and guard(l % p)
    print("quintic gcd", f.gcd(g), "square and recovery pivots", P(l % p), guard(l % p))


for kind in (0, 1):
    show(kind)
