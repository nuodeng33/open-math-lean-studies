"""Real continuation from cubic directions at degree 56, using python-flint."""

from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from flint import arb, arb_mat, arb_poly, ctx

if not __debug__:
    raise RuntimeError("enable assertions")
ctx.prec = 192
n = 55


def evaluate(z):
    DIM = 55
    vals, tape = [], []

    def node(value, *incoming):
        vals.append(value)
        tape.append(incoming)
        return len(vals) - 1

    def add(i, j):
        return node(vals[i] + vals[j], (i, 1), (j, 1))

    def sub(i, j):
        return node(vals[i] - vals[j], (i, 1), (j, -1))

    def mul(i, j):
        return node(vals[i] * vals[j], (i, vals[j]), (j, vals[i]))

    def scaled(i, c):
        return node(vals[i] * c, (i, c))

    def combine(first, basis):
        result = mul(first, basis[0])
        for j, old in enumerate(basis[1:], 1):
            result = add(result, mul(first + j, old))
        return result

    for scalar in z:
        node(arb_poly([scalar]))
    I, X, S, C, Q0, L0, X6, X7, X8, X9, X10 = [
        node(arb_poly([0] * i + [1])) for i in range(11)
    ]
    Q = add(Q0, mul(0, C))
    L = add(L0, mul(1, C))
    h8 = sub(sub(scaled(1, 2), mul(0, 0)), mul(2, add(2, 0)))
    H = add(add(sub(X10, mul(0, X9)), mul(h8, X8)), combine(3, [X7, X6, C]))
    U = [L, Q, S, X]
    V = [H, *U]
    T = mul(add(H, combine(6, U)), add(Q, combine(10, [S, X])))
    M = add(T, combine(12, V))
    R = add(H, combine(17, U))
    N = combine(21, V)
    K = combine(26, V)
    P = add(sub(mul(M, M), mul(N, N)), mul(31, sub(mul(R, R), mul(K, K))))
    B = sub(mul(M, R), mul(N, K))
    W = [B, T, *V, I]
    F = add(P, combine(32, W))
    G = add(P, combine(40, W[:-1]))
    Y = add(mul(F, G), combine(47, W))
    assert vals[Y][56].contains(1) and vals[Y][55].contains(0)
    adj = [arb_poly() for _ in tape]
    adj[Y] = arb_poly([1])
    for i in range(Y, -1, -1):
        for parent, weight in tape[i]:
            adj[parent] = adj[parent] + adj[i] * weight
    residual = arb_mat([[vals[Y][j]] for j in range(DIM)])
    jac = arb_mat([[adj[i][j] for i in range(DIM)] for j in range(DIM)])
    return residual, jac


def nodes(m):
    # rational multiples of pi
    return [(arb.pi() * (2 * j + 1) / (2 * m)).cos() for j in range(m)]


def cosmat(m, d):
    c = [(arb.pi() * k / (2 * m)).cos() for k in range(4 * m)]
    return arb_mat(
        [[c[((2 * j + 1) * k0) % (4 * m)] for k0 in range(d)] for j in range(m)]
    )


# Branch, cubic row times 100, sixth row times 100.
vertices = [
    [(100, 0), (100, 67)],
    [(100, 0), (100, 100), (-58, 100)],
    [(100, 0), (100, -100), (-36, -100)],
    [(100, 0), (100, -100)],
]
rad = arb(2) ** -50


def target(v):
    a, b = v
    return arb_mat([[arb(a * int(i == 3) + b * int(i == 6)) / 100] for i in range(n)])


def upper_max(values):
    # Comparisons of overlapping balls are not total. Compare point upper bounds.
    bounds = [q.upper() for q in values]
    assert all(q.is_finite() and q.is_exact() for q in bounds)
    return max(bounds)


def mt(A):
    return upper_max(abs(a) for a in A.entries())


def approx(raw, p, arc, side, lo, hi):
    assert len(raw) == n and 0 <= lo < hi <= 64 and 0 <= side < len(vertices[arc]) - 1
    f, g = map(target, vertices[arc][side : side + 2])
    vel = (g - f) * (arb(hi - lo) / 128)
    base = f + (g - f) * (arb(hi + lo) / 128)

    def y(t):
        return base + vel * t

    def newton(z, s, count):
        for j in range(count):
            r, J = evaluate(z)
            a = J.solve(y(s) - r)
            z = [(x + d).mid() for x, d in zip(z, a.entries(), strict=True)]
        return z

    x = newton([arb(q) / 10**16 for q in raw], arb(0), 4)
    pts = nodes(p)
    z = [None] * p
    inv = [None] * p
    for order in [range(p // 2 - 1, -1, -1), range(p // 2, p)]:
        v = x
        d = None
        prev = arb(0)
        for j in order:
            s = pts[j]
            if d is not None:
                v = [(a + (s - prev) * b).mid() for a, b in zip(v, d, strict=True)]
            v = newton(v, s, 6)
            r, J = evaluate(v)
            assert all(abs(t) < arb(2) ** -100 for t in (r - y(s)).entries()), (
                "res",
                arc,
                side,
                lo,
                hi,
                j,
            )
            Z = J.inv()
            inv[j] = [a.mid() for a in Z.entries()]
            z[j] = v
            d = (Z * vel).entries()
            prev = s
    C = cosmat(p, p).transpose() * (arb(2) / p)
    for j in range(p):
        C[0, j] = arb(1) / p
    return C * arb_mat(z), C * arb_mat(inv), y


def endpoint(Z, sign):
    return [sum(Z[i, j] * sign**i for i in range(Z.nrows())) for j in range(n)]


def sample_count(Z, B, p):
    # For each j use the integer ceiling of log2(rho**j).
    zbound = [upper_max(abs(u) for u in row) for row in Z.tolist()]
    bbound = [upper_max(abs(u) for u in row) * n for row in B.tolist()]
    for power in [80, 64, 48, 40]:
        w = [2 ** ((power * j + p - 1) // p) for j in range(p)]
        if (
            sum(u * v for u, v in zip(w, zbound, strict=True)) < 127
            and sum(u * v for u, v in zip(w, bbound, strict=True)) < 2**32
        ):
            return (256 * p + power - 1) // power, power
    return 15 * (p - 1) + 1, 0


def verify(params, p, raw):
    assert p >= 4 and p % 2 == 0 and p <= 106
    Z, B, y = approx(raw, p, *params)
    assert Z[0, 31] - sum(abs(Z[j, 31]) for j in range(1, p)) > arb(2) ** -16
    assert all(sum(abs(z) for z in col) < 64 for col in Z.transpose().tolist())
    left, right = endpoint(Z, -1), endpoint(Z, 1)
    m, power = sample_count(Z, B, p)
    assert 2 * m - 1 < 4096
    eye = arb_mat([[int(i == j) for j in range(n)] for i in range(n)])
    T = cosmat(m, p)
    ys = nodes(m)
    norms = [0.0, 0.0, 0.0]
    for low in range(0, m, 24):
        high = min(low + 24, m)
        X = arb_mat([[T[i, j] for j in range(p)] for i in range(low, high)])
        mat = (X * B).tolist()
        for j, z in enumerate((X * Z).tolist()):
            A = arb_mat(n, n, mat[j])
            f, _ = evaluate(z)
            _, D = evaluate([a + arb(0, rad) for a in z])
            vals = [
                upper_max(sum(map(abs, v)) for v in A.tolist()),
                mt(A * (f - y(ys[low + j]))),
                upper_max(sum(map(abs, v)) for v in (eye - A * D).tolist()),
            ]
            for i, (lim, v) in enumerate(
                zip((arb(2) ** 16, rad / 2**18, arb(2) ** -16), vals, strict=True)
            ):
                assert v < lim, (params, p, i, lim, v)
                norms[i] = max(norms[i], float(v.upper()))
    print(
        "certified",
        *params,
        p,
        m,
        power,
        *(format(d, ".2g") for d in norms),
        flush=True,
    )
    return left, right


def one_arc(arc):
    prev = None
    edge = left = 0
    for line in (
        Path(__file__)
        .with_name("sixth-paths-seeds.txt")
        .read_text(encoding="utf-8-sig")
        .splitlines()
    ):
        i, j, a, b, p, *raw = map(int, line.split())
        assert i in range(4)
        if i != arc:
            continue
        assert j == edge and left == a
        l, r = verify([arc, j, a, b], p, raw)
        if prev is not None:
            assert all(abs(v - u) < rad / 8 for v, u in zip(prev, l, strict=True))
        prev = r
        if b == 64:
            edge += 1
            left = 0
        else:
            left = b
    assert left == 0 and edge == len(vertices[arc]) - 1
    limits = [
        (324, 325, 765, 766),
        (-104, -103, 190, 191),
        (182, 183, 952, 954),
        (-662, -661, 410, 412),
    ]
    t0, t1, u0, u1 = limits[arc]
    t, u = [v + arb(0, rad) for v in prev[:2]]
    assert t0 < 1000 * t < t1 and u0 < 1000 * u < u1
    print("Arc", arc, "PASS including joins and endpoint slopes.", flush=True)
    return edge


if __name__ == "__main__":
    with ProcessPoolExecutor(max_workers=2) as pool:
        assert list(pool.map(one_arc, range(4))) == [1, 2, 2, 1]
    print("PASS: four connected families over perturbed high blocks.")
