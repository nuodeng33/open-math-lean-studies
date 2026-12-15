"""A d-cut. Standalone exact tests on the three finite walls and Q0."""

from flint import fmpq as Qq
from flint import fmpq_mat, fmpq_poly, nmod_mat, nmod_poly

if not __debug__:
    raise RuntimeError("Run with assertions.")
P = 65521


def prod(f, g, k):
    return sum(
        f[i] * g[k - i] for i in range(max(0, k + 1 - len(g)), min(k + 1, len(f)))
    )


def inv(x):
    if isinstance(x, nmod_poly):
        return pow(int(x[0]), -1, P)
    return Qq(1) / x[0]


def target(v, kind):
    M = v[:15] + [0, 1]
    x, y, z = M[14], M[13], M[11]
    if kind != "Q0":
        q, j, a, b, n4, n2, n1, lam, r1, r2, r3, t = v[15:]
        if kind == "F":
            u, w, h = r1, r2, r3
            J = t * h * inv(2 * u * w)
        if kind == "U":
            w, h, J = r1, r2, r3
            u = t * h * inv(2 * w * J)
        if kind == "W":
            u, h, J = r1, r2, r3
            w = t * h * inv(2 * u * J)
        d, f = x - a, y - b
        g = z - a * f - b * d
        m = M[12] - a * d
        H = M[10] - b * f - d * m
        I = M[9] - a * g - f * m
        L = M[7] - g * m - a * I - b * H
        A, B = x - 2 * a, y - 2 * b
        C = z - 2 * a * y - 2 * b * x + 6 * a * b
        r = t + (y - 3 * b) * u + (x - 3 * a) * w
        N = [
            0,
            n1,
            n2,
            q * L + j * C + r,
            n4,
            q * I + j * B + w,
            q * H + j * A + u,
            q * g,
            j,
            q * f,
            q * d,
            0,
            q,
        ]
        reads = {8: h, 6: h * A + J * u, 5: h * B + J * w, 3: h * C + J * r}
    else:
        Q, j, n6, n5, n4, n3, n2, n1, b, lam, eta, t = v[15:]
        # The Q0 check is on its t=0 restriction only.
        assert not t
        N = [0, n1, n2, n3, n4, n5, n6, Q * (2 * b - y), j, 0, -Q, 0, 0]
        reads = {6: eta, 3: eta * (y - 4 * b)}
    return [
        prod(M, M, k)
        - prod(N, N, k)
        + lam * (N[k] if k < len(N) else 0)
        + reads.get(k, 0)
        for k in [3, *range(5, 31)]
    ]


def jets(kind):
    # In all quotients above the numerator is a multiple of t. At t=0
    # only the constant term of the inverse denominator affects the 1-jet.
    point = [(i + 1) ** 2 + 7 for i in range(26)] + [0]
    # Equivalent output using the rational formulas on dual numbers.
    cols = []
    for j in range(26 if kind == "Q0" else 27):
        u = [nmod_poly([a, int(i == j)], P) for i, a in enumerate(point)]
        yy = target(u, kind)
        cols.append([int(f[1]) for f in yy])
    A = None if kind == "Q0" else int(nmod_mat(cols, P).det())
    C = nmod_mat([r for r in cols[:26]], P)
    L = nmod_mat([r[1:] for r in cols[:26]], P)
    assert L.det()
    m0, n = C.nullspace()
    assert n == 1
    m = [0, 0, 0, int(m0[0, 0]), 0] + [int(m0[j, 0]) for j in range(1, 27)]
    I = [0, 1, 2, 3, 4, 5, 6, 8]
    assert m[3]
    m = [t * pow(m[3], -1, P) % P for t in m]
    G = nmod_mat([[m[i + j] for i in I] for j in I], P)
    assert G.det() and A != 0
    print(kind, A, int(L.det()), int(G.det()))


for kind in ["F", "U", "W", "Q0"]:
    jets(kind)


def sign_perm(src, tgt):
    assert sorted(src) == sorted(tgt) and len(set(src)) == len(src)
    return (-1) ** sum(
        src.index(x) > src.index(y) for i, x in enumerate(tgt) for y in tgt[i + 1 :]
    )


assert sign_perm(list(range(31)), [3, *range(5, 31), 4, 2, 1, 0]) == -1
src = ["M" + str(i) for i in range(15)] + [
    "q",
    "j",
    "a",
    "b",
    "n4",
    "n2",
    "n1",
    "lam",
    "u",
    "w",
    "h",
    "D",
]
tgt = [
    "u",
    "w",
    "M11",
    "M14",
    "M13",
    "M10",
    "M9",
    "M7",
    "a",
    "b",
    "D",
    "M12",
    "M8",
    "M6",
    "M5",
    "M4",
    "M3",
    "M2",
    "M1",
    "M0",
    "q",
    "j",
    "n4",
    "n2",
    "n1",
    "lam",
    "h",
]
assert sign_perm(src, tgt) == 1
assert (
    sign_perm(
        ["q", "j", "n6", "n5", "n4", "n3", "n2", "n1", "b", "lam", "h", "a"],
        ["q", "j", "a", "b", "n4", "n2", "n1", "lam", "n6", "n5", "h", "n3"],
    )
    == -1
)
assert sign_perm(["w", "h", "J", "D"], ["J", "w", "h", "D"]) == 1
assert sign_perm(["u", "h", "J", "D"], ["u", "J", "h", "D"]) == -1
assert sign_perm(list(range(11)), [1, 8, 2, 0, 3, 4, 5, 6, 7, 9, 10]) == -1
assert sign_perm(list(range(5, 16)), [15, 14, 13, 12, 11, 10, 6, 9, 8, 7, 5]) == 1


def Q0_test(sign):
    # Independently compare the 26 by 26 wall minor with the four square-root rows.
    point = [Qq(((i + 1) ** 2 + 7) % 19 - 5) for i in range(26)] + [Qq(0)]
    point[15] = Qq(sign * 3)
    cols = []
    for j in range(26):
        vals = target([fmpq_poly([x, int(i == j)]) for i, x in enumerate(point)], "Q0")
        cols.append([y[1] for y in vals[1:]])
    det = fmpq_mat(cols).det()
    assert det
    Y = [Qq(0)] * 33
    Y[32] = Qq(1)
    Y[5:31] = [y[0] for y in vals[1:]]
    S = [Qq(0)] * 16 + [Qq(1)]
    for n in range(15, -1, -1):
        S[n] = (Y[n + 16] - prod(S, S, n + 16)) / 2
    R = [Y[i] - prod(S, S, i) for i in range(16)]
    Q, j, n6 = point[15:18]
    b = point[23]
    a = -2 * j / Q - S[14]
    B = S[13] - 4 * b
    c = -2 * n6 / Q + j * j / (Q * Q) - S[12] - S[14] * a
    v = 1 / (Q * Q)
    cols = []
    for i in range(4):
        A, H, C, V = [fmpq_poly([x, int(j == i)]) for j, x in enumerate([a, B, c, v])]
        D = [C, H, A, 0, 1]
        W = fmpq_poly([1 / V[0], -V[1] / V[0] ** 2])
        root = [fmpq_poly([1])]
        for n in range(1, 16):
            k = 20 - n
            rad = prod(D, S, k) + W * prod(D, D, k) / 4 - V * (R[k] if k < 16 else 0)
            root.append((rad - prod(root, root, n)) / 2)
        assert all(not root[n][0] for n in [11, 12, 13, 15])
        cols.append([root[n][1] for n in [11, 12, 13, 15]])
    small = fmpq_mat(cols).det()
    assert det == -(2**29) * Q**9 * small
    print("Q0 rational check", sign, det / small)


for sign in [-1, 1]:
    Q0_test(sign)


def product(f, g):
    return [prod(f, g, i) for i in range(len(f) + len(g) - 1)]


def quotient(f, g):
    assert g[-1] == 1
    out = [0] * (len(f) - len(g) + 1)
    for i in range(len(out) - 1, -1, -1):
        out[i] = f[i + len(g) - 1] - prod(out, g, i + len(g) - 1)
    return out


def cut(v, Y, S):
    # Recover M and the translated half-difference directly. Differentiate in
    # q rather than K, preserving orientation at q>0.
    q, u, w, l, g, b, a = v
    qi = fmpq_poly([1 / q[0], -q[1] / q[0] ** 2])
    k = q * q
    e = [0, b, a, 0, 1]
    Z = [k * x for x in quotient(S, e)]
    for i, x in enumerate(quotient(S, product(e, e))):
        Z[i] -= l * x
    Z[6] += u
    Z[5] += w
    Z[4] = g * qi**2
    for i in range(4):
        Z[i] = fmpq_poly([])
    Z = [x * qi for x in Z]
    M = S.copy()
    for i, x in enumerate(quotient(product(Z, Z), S)):
        M[i] += x / 2
    M[0] -= k * k / 8

    def res(i):
        return Y[i] - prod(M, M, i) + prod(Z, Z, i)

    for i in range(3, -1, -1):
        Z[i] = -res(i + 12) * qi / 2
    assert all(not res(i)[0] and not res(i)[1] for i in range(12, 25))
    x, y, z = S[14], S[13], S[11]
    m = S[12] - a * (x - a)
    H6 = S[10] - b * (y - b) - (x - a) * m
    H5 = S[9] - a * (z - a * (y - b) - b * (x - a)) - (y - b) * m
    H3 = S[7] - (z - a * (y - b) - b * (x - a)) * m - a * H5 - b * H6
    d = (
        q * Z[3]
        - k * H3
        - q * Z[8] * (z - 2 * a * y - 2 * b * x + 6 * a * b)
        - (y - 3 * b) * u
        - (x - 3 * a) * w
    )
    A = res(6) - (x - 2 * a) * res(8)
    B = res(5) - (y - 2 * b) * res(8)
    return [res(i) for i in [11, 10, 9, 7]] + [2 * w * A, u * B - w * A, d]


def finite_test(kind):
    point = [Qq(((i + 1) ** 2 + 7) % 19 - 5) for i in range(26)] + [Qq(0)]
    point[15] = Qq(3)
    point[23:26] = [Qq(5), Qq(2), Qq(-7)]
    cols = []
    for j in range(26):
        vals = target([fmpq_poly([x, int(i == j)]) for i, x in enumerate(point)], kind)
        cols.append([y[1] for y in vals[1:]])
    det = fmpq_mat(cols).det()
    Y = [Qq(0)] * 33
    Y[32] = Qq(1)
    Y[5:31] = [y[0] for y in vals[1:]]
    S = [Qq(0)] * 16 + [Qq(1)]
    for n in range(15, -1, -1):
        S[n] = (Y[n + 16] - prod(S, S, n + 16)) / 2
    q, j, a, b, n4 = point[15:20]
    m = S[12] - a * (S[14] - a)
    i1, i2, i3 = point[23:26]
    u, w = {"F": (i1, i2), "U": (0, i1), "W": (i1, 0)}[kind]
    fac = {"F": u * w, "U": -w * i3, "W": u * i3}[kind]
    p = [q, q * u, q * w, q * q * m - q * j, q**3 * n4, b, a]
    cols = []
    for j in range(7):
        rows = cut([fmpq_poly([x, int(i == j)]) for i, x in enumerate(p)], Y, S)
        assert all(not e[0] for e in rows)
        cols.append([e[1] for e in rows])
    small = fmpq_mat(cols).det()
    assert small and -small * 2**17 * q**7 == fac * det
    print(
        kind,
        "finite sign check",
        int(det * fac > 0) * 2 - 1,
        "ratio",
        -small / (fac * det),
    )


for kind in ["F", "U", "W"]:
    finite_test(kind)
