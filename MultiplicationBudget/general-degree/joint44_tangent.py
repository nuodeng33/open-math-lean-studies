"""Exact generic tangent checks for joint 44 and 24, using only Python."""

if not __debug__:
    raise RuntimeError("enable assertions")


def add(*xs):
    return tuple(map(sum, zip(*xs, strict=True)))


def scale(c, x):
    return tuple(c * u for u in x)


def mul(x, y):
    return tuple(sum(x[j] * y[i - j] for j in range(i + 1)) for i in range(25))


X = [tuple(int(i == j) for i in range(25)) for j in range(25)]
O = scale(0, X[0])


def lin(x, cs):
    return add(*(scale(c, u) for c, u in zip(cs, x, strict=True)))


def example(data, weak=False):
    v = [X[6], X[5], X[4], X[3], X[2], X[1]]
    H = add(X[8], lin(v, data[2:8]))
    L = add(X[4], lin([X[2], X[1]], data[:2]))
    T = mul(H, L)
    U = [H, X[4], X[2], X[1]]
    V = [T, *U, X[0]]
    A = add(T, lin(U, data[8:12]))
    B = add(T, lin(U, data[12:16]))
    P = mul(A, B)
    c = data[16]
    C = lin(X[:7], data[17:24])
    D = lin(X[:7], data[24:31])
    G = add(mul(mul(H, H), add(L, scale(c, X[0]))), mul(H, C), D)
    b = data[31]
    F = add(P, scale(b, G), lin(V, data[32:38]))
    eta = data[43]
    v0 = lin(V, data[44:50])
    S = add(F, scale(eta, G), v0)
    xx = []
    assert H[3] - H[6] * L[1] - H[5] * L[2] + 2 * L[2] * L[1]

    def Bf(v):
        return v + (0,) * (45 - len(v))

    def product(f, g):
        return tuple(
            sum(f[x] * g[k - x] for x in range(max(k - 24, 0), min(k, 24) + 1))
            for k in range(45)
        )

    def col(y, s):
        return list(y[1:43]) + list(s[:23])

    def diff(df, dg, dv=O, dw=O):
        return col(
            add(product(df, G), product(F, dg), Bf(dw)), add(df, scale(eta, dg), dv)
        )

    for dl, dh in [(X[2], O), (X[1], O)] + [(O, t) for t in v]:
        dt = add(mul(dh, L), mul(H, dl))
        dg = add(
            scale(2, mul(mul(H, dh), add(L, scale(c, X[0])))),
            mul(mul(H, H), dl),
            mul(dh, C),
        )
        df = add(
            mul(add(dt, scale(data[8], dh)), B),
            mul(add(dt, scale(data[12], dh)), A),
            scale(b, dg),
            scale(data[32], dt),
            scale(data[33], dh),
        )
        dw = add(scale(data[38], dt), scale(data[39], dh))
        dv = add(scale(data[44], dt), scale(data[45], dh))
        xx.append(diff(df, dg, dv, dw))
    for q in (B, A):
        xx.extend(diff(mul(u, q), O) for u in U)
    xx.extend(
        diff(scale(b, g), g) for g in [mul(H, H), *(mul(H, z) for z in X[:7]), *X[:7]]
    )
    xx.extend(diff(f, O) for f in [G, *V])
    xx.extend(col(Bf(z), O) for z in V[:-1])
    xx.extend(col(Bf(O), z) for z in [G, *V])
    if weak:
        xx.append(diff(X[5], O))
    rows = [j for j in range(23) if j not in [0, 1, 2, 4, 8, 12, 20]]
    left = [col(Bf(X[j]), O) for j in rows]
    right = [col(Bf(O), X[j]) for j in rows]
    return xx, left, right, H, T, F, G, S, rows


def gauss(A, p=1009):
    B = [list(row) for row in A]
    heads = []
    j = 0
    for i in range(len(B[0])):
        k = next((k for k in range(j, len(B)) if B[k][i] % p), None)
        if k is None:
            continue
        B[k], B[j] = B[j], B[k]
        B[j] = [x * pow(B[j][i], -1, p) % p for x in B[j]]
        for ll in range(len(B)):
            if ll != j:
                q = B[ll][i]
                B[ll] = [(x - q * y) % p for x, y in zip(B[ll], B[j], strict=True)]
        heads.append(i)
        j += 1
    return B[:j], heads


def kernels(xx, p=1009):
    C, H = gauss(xx, p)
    Q = [i for i in range(len(xx[0])) if i not in H]
    return [
        [
            int(i == j) if i not in H else -C[H.index(i)][j] % p
            for i in range(len(xx[0]))
        ]
        for j in Q
    ]


def pairing(A, B, p=1009):
    return [[sum(x * y for x, y in zip(a, b, strict=True)) % p for b in B] for a in A]


def determinant_mod(B, p):
    A = [list(row) for row in B]
    d = 1
    for i in range(len(A)):
        k = next((j for j in range(i, len(A)) if A[j][i] % p), None)
        if k is None:
            return 0
        if i != k:
            d = -d
            A[k], A[i] = A[i], A[k]
        d = d * A[i][i] % p
        inv = pow(A[i][i], -1, p)
        for j in range(i + 1, len(A)):
            t = A[j][i] * inv % p
            A[j] = [(x - t * y) % p for x, y in zip(A[j], A[i], strict=True)]
    return d


def check(weak=False, p=1009):
    data = [i * i % 41 - 10 for i in range(1, 51)]
    xx, left, right, _H, _T, _F, _G, _S, rows = example(data, weak)
    assert len(xx) == 50 + int(weak)
    N = kernels(xx, p)
    assert len(N) == 65 - len(xx)
    print("weak" if weak else "marked", "rank", len(xx))
    A = pairing(N, left, p)
    B = pairing(N, right, p)

    def rank(arr):
        return len(gauss(arr, p)[1])

    assert rows[:11] == [3, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16]
    assert rows[:7] == [3, 5, 6, 7, 9, 10, 11]
    assert rank([v[42:] for v in xx]) == 23
    assert rank([v[:42] for v in xx]) == 42

    # Pencil determinants formed in the normal quotient.
    def minor(I):
        M = []
        for t in range(12):
            d = determinant_mod(
                [[A[j][i] + t * B[j][i] for i in range(11)] for j in I], p
            )
            M.append([pow(t, k, p) for k in range(12)] + [d])
        return [row[-1] for row in gauss(M, p)[0]]

    f = minor(range(11))
    g = minor([*range(10), 11])
    syl = [[0] * j + poly + [0] * (10 - j) for poly in [f, g] for j in range(11)]
    res = determinant_mod(syl, p)
    print("pencil", f, g, "Sylvester", res)
    assert res == (649 if weak else 725) and f[-1] and g[-1]
    if not weak:
        assert rank([a[:12] for a in A]) == 12
        assert rank([a[:7] + b[:7] for a, b in zip(A, B, strict=True)]) == 14
        assert rank(A + B) == 16
        print("old-readout ranks", 12, 14, 16)


check()
check(True)
