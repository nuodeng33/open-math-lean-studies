"""Seven real positions of a single weak pencil, with a transverse 3-slice."""

from itertools import combinations

from flint import fmpq as Q
from flint import fmpq_poly as Poly
from flint import nmod_mat as Mat
from flint import nmod_poly as P

x = Poly([0, 1])
p = x**2 + Q(4, 5) * (x + 1)
A = x**2 + 2 * x
C = -Q(55, 36) * p - (231458 + 11285 * x) / 10**14
E = -Q(73, 36) * p + (2335 + 251471 * x) / 10**14
D = Q(4, 3) * A**2 - p * E
T = p * C + D
R = T**2 - A**2 * D
data = [p, 2 * A, 2 * A, 2 * C, 2 * C, Q(3, 2) * E]


def vecadd(x, y, s=1):
    return [a + s * b for a, b in zip(x, y, strict=True)]


def quad(uvh, y):
    u, v, h = uvh
    a, b, c, d = y
    return [
        a * a,
        2 * a * c,
        2 * a * d,
        2 * b * c - u * b * b,
        2 * b * d - v * b * b,
        2 * c * d - h * b * b,
    ]


def dot(x, y):
    return sum((a * b for a, b in zip(x, y, strict=True)), Poly([]))


def params():
    d, e, t4, t2, t1 = map(Q, [2, 2, -4, 0, 4])
    u, v, h = Q(2), Q(2), Q(3, 2)
    a, b = u + 2 * d, v + 2 * e
    c = h + a * e + b * d - 2 * d * e
    P = list(map(Q, [3, 2, 0, 3]))
    W = [Q(1), Q(11, 6), Q(1), Q(1)]
    mn = vecadd(quad((u, v, h), vecadd(P, W, x)), data, -1)
    assert max(f.degree() for f in mn) <= 1
    readouts = [1, -1, 4, -2, 0, -2, -3, 0, 4, -2, 0, -3, -3, 1, 3, 4, -3, 1]
    return (
        [d, e, a, b, t4, c, t2, t1]
        + P
        + W[1:]
        + [f[j] / 4 for j in range(2) for f in mn]
        + list(map(Q, readouts))
    )


def unpack(z):
    d, e, a, b, t4, c, t2, t1 = z[:8]
    u, v, h = a - 2 * d, b - 2 * e, c - a * e - b * d + 2 * d * e
    H = x**8 + a * x**6 + b * x**5 + t4 * x**4 + c * x**3 + t2 * x**2 + t1 * x
    L = x**4 + d * x**2 + e * x
    T = H * L
    small = [H, L, x * x, x]
    V = [T, *small, x**0]
    B = [H * H, H * x * x, H * x, L * x * x, L * x, x**3]
    P = z[8:12]
    W = [Q(1)] + z[12:15]
    M = z[15:21]
    N = z[21:27]
    F = T * T + T * dot(P, small) + dot(M, B) + dot(z[27:33], V)
    G = T * dot(W, small) + dot(N, B) + dot(z[33:39], V)
    Y = F * G + dot(z[39:], V)
    return (u, v, h), small, V, P, W, M, N, F, G, Y


q = 1000003


def reduceQ(v):
    v = Q(v)
    return int(v.p) * pow(int(v.q), -1, q) % q


def redpoly(f):
    return P(list(map(reduceQ, f.coeffs())), q)


def reduceM(mat):
    return Mat([[reduceQ(k) for k in row] for row in mat], q)


def cross(a, b):
    return [
        (a[(i + 1) % 3] * b[(i + 2) % 3] - a[(i + 2) % 3] * b[(i + 1) % 3]) % q
        for i in range(3)
    ]


def inner(a, b):
    return sum(x * y for x, y in zip(a, b)) % q


def evaluate(z):
    (u, v, h), _, _, P0, W, M, N, _, _, Y = unpack(z)
    _, a, b, c, d, _ = vecadd(quad((u, v, h), vecadd(P0, W, x)), vecadd(M, N, x), -4)
    delta = v * a - u * b
    numerator = v * c - u * d
    assert Y[44] == 1 and not Y[43]
    return (
        [Y[i] for i in range(43)]
        + [numerator[i] for i in range(3)]
        + [delta[i] for i in range(3)]
    )


def jac(z):
    cols = []
    # Every coordinate has degree at most eight on lines changing only one input.
    for i in range(len(z)):
        vals = []
        for j in [1, -1, 2, -2, 3, -3, 4, -4]:
            g = z.copy()
            g[i] += j
            vals.append(evaluate(g))
        cols.append(
            [
                sum(
                    a * b
                    for a, b in zip(
                        row, [672, -672, -168, 168, 32, -32, -3, 3], strict=True
                    )
                )
                / 840
                for row in zip(*vals, strict=True)
            ]
        )
    return reduceM(cols).transpose()


def base_point():
    # The same weak entries with the two tiny affine adjustments removed.
    pure = [p, 2 * A, 2 * A, -Q(55, 18) * p, -Q(55, 18) * p, -Q(73, 24) * p]
    z = params()
    for j in range(2):
        for i in range(6):
            z[15 + 6 * j + i] += (data[i][j] - pure[i][j]) / 4
    (u, v, h), _, _, p0, w, m, n, _, _, _ = unpack(z)
    assert vecadd(quad((u, v, h), vecadd(p0, w, x)), vecadd(m, n, x), -4) == pure
    L = Q(4, 3) * A * A + Q(73, 36) * p * p
    B = -Q(55, 36) * p * p + L
    assert 36 * (B * B - A * A * L) == (p * p - A * A) * (9 * p * p - 16 * A * A)
    j = jac(z)
    rows = j.tolist()
    top = Mat(rows[:43], q)
    Z = Mat(rows[43:], q)
    normals = []
    for t in [Q(-2, 7), Q(-2, 5), Q(-1), Q(-6, 5), Q(-6), Q(2, 3), Q(2, 5)]:
        assert p(t) > 0 and A(t) and B(t) ** 2 == A(t) ** 2 * L(t)
        v = B(t) / (p(t) * A(t))
        normals.append(list(map(reduceQ, [1, t, t * t, -v, -v * t, -v * t * t])))
    extra = (Mat(normals, q) * Z).tolist()
    assert all(Mat(top.tolist() + list(two), q).det() for two in combinations(extra, 2))
    print("Unperturbed rational positions, all 21 pairs regular")


def main():
    assert all(q % i for i in range(2, 1002))
    base_point()
    marks = [Q(-2, 7), Q(-2, 5), Q(-1), Q(-6, 5), Q(-6), Q(2, 3), Q(2, 5)]
    eps = Q(1, 1000)
    assert R.degree() == 7 and R.gcd(p * A).degree() == 0
    assert min(abs(a - b) for a, b in combinations(marks, 2)) > 2 * eps
    assert all(R(r - eps) * R(r + eps) < 0 for r in marks)
    print("Seven disjoint sign changes and degree seven")
    z = params()
    (u, v, h), _, _, P0, W, M, N, _, _, Y = unpack(z)
    assert (u, v, h) == (2, 2, Q(3, 2))
    assert vecadd(quad((u, v, h), vecadd(P0, W, x)), vecadd(M, N, x), -4) == data
    assert Y.degree() == 44 and Y[43] == 0
    print("Centered monic ordinary coefficients in increasing order", Y.coeffs())
    chi = redpoly(R)
    ts = sorted(int(i) for i, _ in chi.roots())
    assert len(ts) == 7 and chi.degree() == 7
    print("Residues modulo", q, ts)
    matrix = jac(z)
    j = Mat(matrix.tolist()[:43], q)
    jextra = Mat(matrix.tolist()[43:], q)
    norms = []
    for t in ts:
        g = int(redpoly(T)(t)) * pow(int(redpoly(p * A)(t)), -1, q) % q
        norms.append([1, t, t * t % q, (-g) % q, (-g * t) % q, (-g * t * t) % q])
    tr = Mat(norms, q) * jextra
    top = Mat(j.tolist() + [[int(i == t) for i in range(45)] for t in [0, 1]], q)
    print("Prefix pivot", top.det())
    assert int(top.det()) == 977927
    mat = (tr * top.inv()).tolist()
    cols = [43, 44, 3, 5, 6]
    w = [[int(row[i]) for i in cols] for row in mat]
    print("Seven normal rows on d,e and slots 3,5,6", w)
    for n in range(2, 6):
        cs = [
            Mat([r[: n if n == 2 else 5] for r in pick], q).rank()
            for pick in combinations(w, n)
        ]
        assert set(cs) == {n}
        print(len(cs), "subsets of size", n, "have rank", n)
    rows = []
    for i, j, k in combinations(range(7), 3):
        a, b, c = w[i], w[j], w[k]
        xs = cross([a[0], b[0], c[0]], [a[1], b[1], c[1]])
        y = [inner(xs, [a[r], b[r], c[r]]) for r in [2, 3, 4]]
        rows.append(((i, j, k), y))
    assert all(any(cross(g, h)) for (_, g), (_, h) in combinations(rows, 2))
    count = 0
    for (i, g), (j, h), (k, l) in combinations(rows, 3):
        dep = inner(g, cross(h, l)) == 0
        assert dep == (len(set(i + j + k)) == 4)
        count += int(dep)
    assert count == 140
    print(
        "35 walls, 595 independent pairs, 140 forced triples, 6405 independent triples"
    )
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    main()
