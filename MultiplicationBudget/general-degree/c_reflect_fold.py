"""Exact Jacobian and fold tests for C reflections. Standard Python only."""

P = 101
SEED = [
    2,
    -2,
    3,
    10,
    1,
    -2,
    1,
    1,
    3,
    2,
    -3,
    2,
    1,
    2,
    4,
    -3,
    2,
    2,
    3,
    -5,
    0,
    4,
    3,
    -1,
    5,
    2,
    5,
]


def inv(a):
    return pow(a, -1, P)


def inverse(A):
    n = len(A)
    z = [
        [v % P for v in row] + [int(i == j) for j in range(n)]
        for i, row in enumerate(A)
    ]
    det = 1
    for i in range(n):
        k = next((j for j in range(i, n) if z[j][i]), None)
        if k is None:
            return 0, None
        if k != i:
            z[k], z[i] = z[i], z[k]
            det = -det
        a = z[i][i]
        det = det * a % P
        d = inv(a)
        z[i] = [d * v % P for v in z[i]]
        for k in range(n):
            a = z[k][i]
            if k != i and a:
                z[k] = [(b - a * c) % P for b, c in zip(z[k], z[i])]
    return det, [row[n:] for row in z]


def gcd(a, b):
    a = a[:]
    b = b[:]
    while a and not a[-1]:
        a.pop()
    while b and not b[-1]:
        b.pop()
    if not b:
        return [v * inv(a[-1]) % P for v in a]
    while len(a) >= len(b):
        z = a[-1] * inv(b[-1]) % P
        for i in range(1, len(b) + 1):
            a[-i] = (a[-i] - z * b[-i]) % P
        while a and not a[-1]:
            a.pop()
    return gcd(b, a)


def add(*terms):
    coeffs = [0] * max(map(len, terms))
    for f in terms:
        for i, a in enumerate(f):
            coeffs[i] += a
    return [v % P for v in coeffs]


def mul(f, g):
    vals = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            vals[i + j] += a * b
    return [v % P for v in vals]


def scale(a, f):
    return [a * v % P for v in f]


def wall(c, k):
    A, B, C, chi, F, G, H = c[:7]
    L, M, W, z = c[17:21]
    if k == 4:
        chi = (A * B * inv(2) + z * c[3]) % P
    D = [H, G, F, chi, C, B, A, 0, 1]
    T = [0] * 12 + [1]
    T[7] = chi + A * c[8] + B * c[7] - 2 * A * B
    for j, t in zip([10, 9, 8, 6, 5, 4, 3, 2, 1, 0], c[7:17]):
        T[j] = t
    if k == 4:
        e = [0, B * inv(2), A * inv(2), 0, 1]
        w = add(scale(L, D), [0, W, M])
        extra = [0, 0, 0, c[3]]
    else:
        e = [0] * k + [1]
        w = add(scale(L, D), [0, 0, 0, 0, M], [0] * (3 - k) + [W])
        extra = [0]
    V = add(scale(c[21], D), [c[25], c[24], c[23], 0, c[22]])
    Z = add(mul(T, T), scale(-2, mul(e, w)), scale(-z, mul(w, w)), V, extra)
    y = add(mul(D, Z), scale(c[26], T))
    return [y[3]] + y[5:31]


def interp(xs):
    return inverse([[pow(x, j, P) for j in range(len(xs))] for x in xs])[1]


DIFF = interp(range(10))


def step(c, k, v, order):
    y = [wall([(u + i * d) % P for u, d in zip(c, v)], k) for i in range(10)]
    return [sum(a * b for a, b in zip(DIFF[order], row)) % P for row in zip(*y)]


def jac(c, k):
    cols = [step(c, k, [int(j == i) for j in range(27)], 1) for i in range(27)]
    return list(map(list, zip(*cols)))


def witness(k):
    c = SEED[:]
    c[24] = 0
    base = jac(c, k)
    c[24] = 1
    one = jac(c, k)
    xs = []
    vals = []
    for r in range(P):
        c[24] = r
        A = [
            [(u + r * (v - u)) % P for u, v in zip(row, row1)]
            for row, row1 in zip(base, one)
        ]
        det, B = inverse(A)
        if not det:
            continue
        u = [det * row[0] % P for row in B]
        v = [det * z % P for z in B[20]]
        a2 = step(c, k, u, 2)
        fold = sum(a * b for a, b in zip(v, a2)) % P
        xs.append(r)
        vals.append([det, u[20], fold])
        if len(xs) == 14:
            break

    def coeffs(column):
        return [sum(a * b for a, b in zip(row, column)) % P for row in interp(xs)]

    D, U, T = map(coeffs, zip(*vals))
    assert D[3] and not any(D[4:]) and not any(U[5:])
    D = D[:4]
    print(k, D, U[:5], T)
    for W in [[D[1], 2 * D[2], 3 * D[3]], U, T]:
        assert gcd(D, W) == [1], gcd(D, W)


if __name__ == "__main__":
    for j in [1, 2, 4]:
        witness(j)
