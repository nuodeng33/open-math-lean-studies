"""Pure integer Jacobian rank in the marked pair source. No target inversion."""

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


def determinant(A):
    B = [list(row) for row in A]
    d = sign = 1
    for i in range(len(B) - 1):
        if not B[i][i]:
            j = next((j for j in range(i + 1, len(B)) if B[j][i]), None)
            if j is None:
                return 0
            B[i], B[j] = B[j], B[i]
            sign = -sign
        for j in range(i + 1, len(B)):
            for k in range(i + 1, len(B)):
                B[j][k], r = divmod(B[j][k] * B[i][i] - B[j][i] * B[i][k], d)
                assert r == 0
        d = B[i][i]
    return sign * B[-1][-1]


def jac(data):
    v = [X[6], X[5], X[4], X[3], X[2], X[1]]
    H = add(X[8], lin(v, data[2:8]))
    L = add(X[4], lin([X[2], X[1]], data[:2]))
    assert H[3] - H[6] * L[1] - H[5] * L[2] + 2 * L[2] * L[1]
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

    def col(f, g):
        return f[:23] + g[:19]

    xx = []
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
        xx.append(col(df, dg))
    for q in (B, A):
        xx.extend(col(mul(u, q), O) for u in U)
    xx.extend(
        col(scale(b, g), g) for g in [mul(H, H), *(mul(H, z) for z in X[:7]), *X[:7]]
    )
    xx.extend(col(f, O) for f in [G, *V])
    xx.extend(col(add(mul(X[i], G), scale(-int(i == 4), F)), O) for i in (4, 2, 1))
    return xx


data = ([1, 2, 3, 4, 1, 5, 3, 1] * 5)[:38]
matrix = jac(data)
assert len(matrix) == 41 and all(len(row) == 42 for row in matrix)
val = determinant([x[:41] for x in matrix])
print("exact determinant, first 41 rows of the augmented Jacobian:", val)
assert val == -3464239104
