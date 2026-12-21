"""Full critical factors and all line projections of the seven-product chart."""

from itertools import pairwise

if not __debug__:
    raise RuntimeError("Run without optimization")
p = 65537
wt = [
    2,
    3,
    2,
    3,
    4,
    5,
    6,
    7,
    4,
    8,
    10,
    11,
    4,
    6,
    7,
    4,
    8,
    10,
    11,
    0,
    4,
    6,
    7,
    8,
    4,
    12,
    16,
    20,
    22,
    23,
    24,
    8,
    12,
    16,
    18,
    19,
    20,
    32,
    36,
]


def reduction(x):
    return x if p is None else x % p


def x(j):
    return [0] * j + [1]


def sc(c, a):
    return [reduction(v * c) for v in a]


def plus(*args):
    z = [0] * max(len(a) for a in args)
    for a in args:
        for i, c in enumerate(a):
            z[i] += c
    return [reduction(v) for v in z]


def mul(a, b):
    z = [0] * (len(a) + len(b) - 1)
    for i, c in enumerate(a):
        if c:
            for j, d in enumerate(b):
                z[i + j] += c * d
    return [reduction(v) for v in z]


def col(c, a):
    return plus(*(sc(v, y) for v, y in zip(c, a)))


def jac(z):
    """CUBIC-LINE seven-product derivative before deleting the four free rows."""
    H = [0, *z[2:8][::-1], 0, 1]
    L = [0, z[1], z[0], 0, 1]
    T = mul(H, L)
    V = [H, x(4), x(2), x(1)]
    U = [T] + V + [[1]]
    M = plus(T, col(z[8:12], V))
    R = plus(H, col(z[12:15], V[1:]))
    N = col(z[15:19], V)
    K = col(z[19:23], V)
    k, b = (z[23], z[24])
    E = plus(mul(R, R), sc(-1, mul(K, K)))
    A = plus(mul(M, M), sc(-1, mul(N, N)), sc(k, E))
    B = plus(mul(M, R), sc(-1, mul(N, K)))
    F = plus(A, sc(b, B), col(z[25:31], U))
    G = plus(B, col(z[31:37], U))
    C = plus(F, sc(b, G))
    dM = plus(sc(2, mul(M, G)), mul(R, C))
    dR = plus(sc(2 * k, mul(R, G)), mul(M, C))
    dN = plus(sc(-2, mul(N, G)), sc(-1, mul(K, C)))
    dK = plus(sc(-2 * k, mul(K, G)), sc(-1, mul(N, C)))
    dT = plus(dM, sc(z[25], G), sc(z[31], F), [z[37]])
    dH = plus(
        mul(L, dT),
        sc(z[8], dM),
        dR,
        sc(z[15], dN),
        sc(z[19], dK),
        sc(z[26], G),
        sc(z[32], F),
        [z[38]],
    )
    dL = mul(H, dT)
    cols = [mul(x(j), dL) for j in [2, 1]] + [mul(x(j), dH) for j in [6, 5, 4, 3, 2, 1]]
    cols += [mul(W, Y) for W, I in [(dM, V), (dR, V[1:]), (dN, V), (dK, V)] for Y in I]
    cols += [mul(E, G), mul(B, G)] + [mul(W, Y) for W in [G, F] for Y in U] + [T, H]
    assert len(cols) == len(z) == 39
    rows = [[v[i] if i < len(v) else 0 for v in cols] for i in range(43)]
    Y = plus(mul(F, G), sc(z[37], T), sc(z[38], H))
    assert all(
        reduction(sum(c * x * m for c, x, m in zip(row, z, wt)) - (44 - i) * Y[i]) == 0
        for i, row in enumerate(rows)
    )
    return rows


def fft(x, w):
    if len(x) == 1:
        return x
    y = fft(x[::2], w * w % p)
    z = fft(x[1::2], w * w % p)
    h = 1
    a = []
    b = []
    for c, d in zip(y, z):
        a.append((c + h * d) % p)
        b.append((c - h * d) % p)
        h = h * w % p
    return a + b


def trim(a):
    while a and (not a[-1]):
        a.pop()
    return a


def gcd(a, b):
    while b:
        t = pow(b[-1], -1, p)
        while len(a) >= len(b):
            s = a[-1] * t % p
            i = len(a) - len(b)
            a[i:] = [(c - s * d) % p for c, d in zip(a[i:], b)]
            trim(a)
        a, b = (b, a)
    return sc(pow(a[-1], -1, p), a) if a else []


def sample(A, cs):
    """Determinant followed by selected rows of the adjugate."""
    n = len(A)
    a = [list(t) + [int(i == k) for k in cs] for i, t in enumerate(zip(*A))]
    d = 1
    for j in range(n):
        i = next((i for i in range(j, n) if a[i][j]), None)
        if i is None:
            return None
        if i != j:
            a[i], a[j] = (a[j], a[i])
            d = -d
        c = a[j][j]
        d = d * c % p
        a[j] = sc(pow(c, -1, p), a[j])
        for i in range(j + 1, n):
            c = a[i][j]
            if c:
                a[i] = [(y - c * x) % p for x, y in zip(a[j], a[i])]
    out = [d]
    for j in range(len(cs)):
        v = [0] * n
        for i in range(n - 1, -1, -1):
            v[i] = (a[i][n + j] * d - sum((x * y for x, y in zip(a[i][:n], v)))) % p
        assert all(
            (
                sum((x * y for x, y in zip(v, c))) % p == (d if k == cs[j] else 0)
                for k, c in enumerate(zip(*A))
            )
        )
        out.extend(v)
    return out


def exactdet(A):
    n = len(A)
    d = 1
    s = 1
    for j in range(n - 1):
        i = next((i for i in range(j, n) if A[i][j]), None)
        if i is None:
            return 0
        if i != j:
            A[i], A[j] = (A[j], A[i])
            s = -s
        c = A[j][j]
        for i in range(j + 1, n):
            b = A[i][j]
            for k in range(j + 1, n):
                A[i][k], rem = divmod(A[i][k] * c - b * A[j][k], d)
                assert rem == 0
        d = c
    return s * A[-1][-1]


def vectors(seed):
    a = []
    b = []
    for _ in range(39):
        seed = seed * 48271 % 2147483647
        a.append(seed % 13 - 6)
        seed = seed * 48271 % 2147483647
        b.append(seed % p)
    return (a, b)


def matrix(z):
    J = jac(z)
    return [J[i] for i in [3] + list(range(5, 43))]


def degrees_exact(a):
    global p
    "Exact degree of the determinant on the line varying z19."
    p0 = p
    p = None
    d = []
    for t in range(118):
        z = a[:]
        z[19] = t
        d.append(exactdet(matrix(z)))
    p = p0
    deg = -1
    for j in range(len(d)):
        if d[0]:
            deg = j
        d = [y - x for x, y in pairwise(d)]
    return deg


def guard_h(z):
    return (z[5] - z[2] * z[1] - z[3] * z[0] + 2 * z[0] * z[1]) % p


def run(seed=1763):
    assert all(p % i for i in range(2, 257))
    assert 41 + sum(range(2, 40)) - sum(wt) == 398
    a, b = vectors(seed)
    cols = [38, 2, 3, 5]
    assert sample(matrix(a), cols) and guard_h(a)
    for n in [128, 1024]:
        w = pow(3, (p - 1) // n, p)
        assert pow(w, n // 2, p) == p - 1
        samples = []
        h = 1
        for i in range(n):
            if n == 1024:
                z = [
                    (u * pow(h, m, p) + v) % p if m else u for u, v, m in zip(a, b, wt)
                ]
            else:
                z = a[:]
                z[19] = h
            y = sample(matrix(z), cols)
            assert y is not None
            # Partial derivative in z38 from output rows 6, 5, 3.
            ds = (y[1 + 39 + 2] + y[1 + 78 + 1] + y[1 + 117]) % p
            samples.append(y[:40] + [ds, guard_h(z)])
            h = h * w % p
        polys = [
            trim(sc(pow(n, -1, p), fft(list(f), pow(w, -1, p)))) for f in zip(*samples)
        ]
        full = polys[0]
        print("seed", seed, "size", n, "det degree", len(full) - 1, flush=True)
        assert len(full) - 1 == (43 if n == 128 else 398)
        assert all(gcd(full[:], r[:]) == [1] for r in polys[1:40])
        print("All 39 entries in adjugate row 38 coprime to determinant")
        g = gcd(full[:], polys[40][:])
        y = polys[41]
        assert len(g) == len(y) == (1 if n == 128 else 6)
        assert g == sc(pow(y[-1], -1, p), y)
        print("gcd with octic readout derivative equals monic h", g)
        if n == 128:
            degree = degrees_exact(a)
            print("exact degree", degree, flush=True)
            assert degree == len(full) - 1


if __name__ == "__main__":
    run()
