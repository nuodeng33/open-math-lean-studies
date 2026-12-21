"""Inverse-jet reconstruction tests at the charts of CUBIC-LINE.md.

Every calculation here is modulo 1009, using only the standard library.
Row and register indices are zero based. Polynomial lists are ascending.
"""

P = 1009


def inv(x):
    return pow(x, -1, P)


def plus(*v):
    out = [0] * max(map(len, v))
    for w in v:
        for i, x in enumerate(w):
            out[i] = (out[i] + x) % P
    return out


def scale(k, x):
    return [k * t % P for t in x]


def diff(a, b):
    return plus(a, scale(-1, b))


def mul(*v):
    y = [1]
    for w in v:
        out = [0] * (len(y) + len(w) - 1)
        for i, a in enumerate(y):
            if a:
                for j, b in enumerate(w):
                    out[i + j] += a * b
        y = [x % P for x in out]
    return y


def X(j):
    return [0] * j + [1]


def dot(a, b):
    if len(b) > len(a):
        raise ValueError("long vector")
    return sum(x * y for x, y in zip(a[: len(b)], b, strict=True)) % P


def at(A, v):
    return [dot(q, v) for q in A]


def transpose(A):
    return list(map(list, zip(*A, strict=True)))


def lin(v, V):
    return plus(*(scale(x, row) for x, row in zip(v, V, strict=True)))


def reduce_rows(A):
    out = [row[:] for row in A]
    m = len(out)
    piv = []
    for c in range(len(out[0])):
        k = len(piv)
        j = next((i for i in range(k, m) if out[i][c]), None)
        if j is None:
            continue
        out[j], out[k] = out[k], out[j]
        out[k] = scale(inv(out[k][c]), out[k])
        for i in range(m):
            if i != k and out[i][c]:
                out[i] = diff(out[i], scale(out[i][c], out[k]))
        piv.append(c)
        if k == m:
            break
    return out, piv


def rank(A):
    return len(reduce_rows(A)[1])


def ker(A):
    R, piv = reduce_rows(A)
    n = len(A[0])
    return [
        [
            next((-R[i][j] % P for i, u in enumerate(piv) if u == k), int(j == k))
            for k in range(n)
        ]
        for j in range(n)
        if j not in piv
    ]


def inverse(A):
    n = len(A)
    R, p = reduce_rows([v + [int(i == j) for j in range(n)] for i, v in enumerate(A)])
    if p != list(range(n)):
        raise ArithmeticError("singular")
    return [r[n:] for r in R]


def newpoint(n, seed=1):
    z = []
    for i in range(n):
        seed = seed * 48271 % 2147483647
        z.append(seed % P)
    return z


def data(z):
    n = len(z)
    E = [X(i) for i in [0, 1, 2, 4]]
    L = plus(X(4), lin(z[:2], E[1:3][::-1]))
    H = plus(X(8), lin(z[2:8], [X(i) for i in (6, 5, 4, 3, 2, 1)]))
    T = mul(H, L)
    V = [H, *E[1:][::-1]]
    M = plus(T, lin(z[8:12], V))
    R = plus(H, lin(z[12:15], V[1:]))
    N = lin(z[15:19], V)
    W = [T, *V, X(0)]
    if n == 31:
        F = plus(mul(M, M), scale(-1, mul(N, N)), lin(z[20:25], W[:-1]))
        G = plus(R, [z[19]])
        Y = plus(mul(F, G), lin(z[25:31], W))
        return Y, L, H, T, W, F, G, G
    K = lin(z[19:23], V)
    A = plus(diff(mul(M, M), mul(N, N)), scale(z[23], diff(mul(R, R), mul(K, K))))
    B = diff(mul(M, R), mul(N, K))
    if n == 43:
        F = plus(A, scale(z[24], B), lin(z[25:31], W))
        G = plus(B, lin(z[31:37], W))
        Y = plus(mul(F, G), lin(z[37:43], W))
        return Y, L, H, T, W, F, G, T
    assert n == 55
    old = W[:-1][::-1] + [B, A]
    F = plus(A, lin(z[24:30], old[:6]))
    G = plus(B, lin(z[30:35], old[:5]))
    Z = mul(F, G)
    D = plus(T, lin(z[42:46], old[:4]))
    Y = plus(mul(plus(Z, lin(z[35:42], old)), D), lin(z[46:55], old + [Z, X(0)]))
    return Y, L, H, T, W, F, G, plus(D, [z[53]])


def trim(f):
    a = f[:]
    while a and not a[-1]:
        a.pop()
    return a


def rem(f, g):
    a = trim(f)
    while len(a) >= len(g):
        a = trim(diff(a, [0] * (len(a) - len(g)) + scale(a[-1] * inv(g[-1]), g)))
    return a


def gcd(f, g):
    f, g = trim(f), trim(g)
    while g:
        f, g = g, rem(f, g)
    return scale(inv(f[-1]), f) if f else []


def interp(n):
    return inverse([[pow(i, j, P) for j in range(n + 1)] for i in range(n + 1)])


coef = interp(11)


def jets(z, v):
    values = [data(plus(z, scale(k, v)))[0][:-2] for k in range(12)]
    return lin(coef[1], values), scale(2, lin(coef[2], values))


def det(B):
    a = [v[:] for v in B]
    n = len(a)
    d = 1
    for j in range(n):
        i = next((i for i in range(j, n) if a[i][j]), None)
        if i is None:
            return 0
        if i != j:
            a[i], a[j] = a[j], a[i]
            d = -d
        d = d * a[j][j] % P
        h = scale(inv(a[j][j]), a[j])
        for i in range(j + 1, n):
            if a[i][j]:
                a[i] = diff(a[i], scale(a[i][j], h))
    return d % P


def last_constant(R, V, W, D):
    """Two minors of the matrix in a candidate constant shift."""
    A = [
        [dot(w, mul(q, d)) for d in W]
        for q in [X(0)] + [mul(D, q) for q in V]
        for w in R[:8]
    ]
    B = [[0] * 17] * 8 + [[dot(w, mul(q, d)) for d in W] for q in V for w in R[:8]]
    assert rank(A) == 14 and rank(B) == 15

    def minor(rows, cols):
        def at_shift(x):
            return det([[(A[i][j] + x * B[i][j]) % P for j in cols] for i in rows])

        return trim(at(interp(15), [at_shift(j) for j in range(16)]))

    f = minor(
        [8, 9, 12, 14, 15, 16, 17, 20, 22, 23, 24, 25, 28, 30, 31],
        [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16],
    )
    g = minor(
        [0, 1, 4, 6, 8, 9, 12, 14, 15, 16, 17, 20, 22, 23, 24], list(range(1, 16))
    )
    assert len(f) == 16 and gcd(f, g) == [0, 1]
    print("D shifted minors", f, g, "gcd", gcd(f, g))


def test(n, seed=1):
    z = newpoint(n, seed)
    Y, L, H, T, V, F, G, D = data(z)
    assert Y[-2:] == [0, 1]
    r = n + 1
    k = (r - 8) // 12
    J = transpose([jets(z, X(i))[0] for i in range(n)])
    R = inverse(J)

    def lifted(v):
        w = at(R, v)
        return w, scale(-1, at(R, jets(z, w)[1]))

    u, v = z[2:4]
    if not u * v:
        raise ArithmeticError("invariant domain")

    def branch(s):
        a = s**2 * u % P
        b = s**3 * v % P
        d = (Y[r - 2] - (k + 1) * a) * inv(k) % P
        e = (Y[r - 3] - (k + 1) * b) * inv(k) % P
        c = (a * b + (Y[r - 5] - Y[r - 2] * Y[r - 3] + k * d * e) * inv(k + 1)) % P
        return plus(X(8), scale(a, X(6)), scale(b, X(5)), scale(c, X(3)))

    def forms(s):
        d, dd = lifted(branch(s))

        def t(f):
            return 2 * u * f[3] - 3 * v * f[2]

        return [
            t(d) % P,
            (t(dd) + 2 * u * inv(v) * d[3] ** 2 - 6 * v * inv(u) * d[2] ** 2) % P,
        ]

    a, b = transpose([forms(i) for i in range(11)])
    f, g = at(interp(10), a), at(interp(10), b)

    assert len(trim(f)) == 6 and len(trim(g)) == 11 and gcd(f, g) == [P - 1, 1]
    print(
        "degree",
        r,
        "rank",
        n,
        "first and second polynomials",
        trim(f),
        trim(g),
        "gcd",
        gcd(f, g),
    )
    h = diff(branch(1), H)
    assert not any(h[i] for i in [8, 6, 5, 3])
    coefficient = dot(R[2], plus(X(5), scale(u - z[0], X(3))))
    assert coefficient
    print("coefficient for H6 only", coefficient)
    if n == 31:
        return
    Ldirections = [mul(L, X(i)) for i in [4, 2, 1]]
    M = [[dot(w, d) for d in Ldirections] for w in R[2:4]]
    c = ker(M)
    assert len(c) == 1
    U = lin(c[0], Ldirections)
    d1, d2, d3 = [lifted(d)[1][2:4] for d in (T, U, plus(T, U))]
    assert d1 == [0, 0] and rank([d2, d3]) == 2
    print("affine kernel", c[0], "second derivatives", d1, d2, d3)
    W = (
        [X(i) for i in range(7)]
        + [mul(H, X(i)) for i in range(7)]
        + [mul(H, H), mul(H, T), mul(T, T)]
    )
    # R[:8] vanishes on directions that preserve the first four products.
    assert rank(transpose([w + [0] * (25 - len(w)) for w in W])) == 17

    def bound(A, B):
        return rank([[dot(w, mul(q, d)) for d in B] for q in A for w in R[:8]])

    assert rank(transpose([w + [0] * (25 - len(w)) for w in W + [F, G]])) == 17
    generators = [X(0), F, G]
    assert rank(transpose([w + [0] * (25 - len(w)) for w in generators])) == 3
    if n == 43:
        assert bound(V, generators) == 0
        assert bound(V, W) == 14
        print("terminal equations: rank 14 on 17 columns")
    elif n == 55:
        assert bound(V, V) == 4
        assert bound(V, [D]) == 0
        assert bound([X(0)] + [mul(D, q) for q in V], generators) == 0
        last_constant(R, V, W, D)
        assert bound([X(0)] + [mul(D, q) for q in V], W) == 14
        print("outer multiplier rank 4 on 6, terminal equations rank 14 on 17")
    else:
        raise ValueError("dimension")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for n in (31, 43, 55):
        test(n)
    print("PASS")
