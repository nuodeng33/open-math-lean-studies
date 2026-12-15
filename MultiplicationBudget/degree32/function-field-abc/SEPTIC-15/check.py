from fractions import Fraction as F
from math import comb

import sympy as sy

if not __debug__:
    raise RuntimeError("Enable assertions")

W = [0, 1, 2, 3, 4, 5, 6, 8]


def add(*vecs):
    return [sum(v[j] for v in vecs if j < len(v)) for j in range(max(map(len, vecs)))]


def mul(u, v):
    c = [0] * (len(u) + len(v) - 1)
    for i, a in enumerate(u):
        for j, b in enumerate(v):
            c[i + j] += a * b
    return c


def sm(x, v):
    return [x * a for a in v]


def rev_div(pol, den, n):
    z = []
    for i in range(n + 1):
        x = (pol[i] if i < len(pol) else 0) - sum(
            z[i - j] * den[j] for j in range(1, min(i + 1, len(den)))
        )
        z.append(x * F(1, den[0]))
    return z


def formal_sqrt(Y, n):
    z = [1]
    for i in range(1, n + 1):
        v = Y[32 - i] if i <= 32 else 0
        z.append(F(v - sum(z[j] * z[i - j] for j in range(1, i)), 2))
    return z


def circuit(t):
    A, B, c, d, f, t6, t5, t3, a, b, om, al = t[:12]
    q, j, n4, n2, n1, r, s = t[20:27]
    D = [0, 0, 0, c, 0, B, A, 0, 1]
    T = [0, 0, 0, t3, 0, t5, t6, c + A * f + B * d - 2 * A * B, 0, f, d, 0, 1]
    M = add(
        mul(add(T, sm(om, D)), [0, b, a, 0, 1]), sm(al, T), [*t[19:12:-1], 0, t[12]]
    )
    N = add(sm(q, T), sm(j, D), [0, n1, n2, 0, n4])
    Y = add(
        mul(M, M),
        sm(-1, mul(N, N)),
        sm(r, T),
        sm(s, D),
        [t[30], t[29], t[28], 0, t[27]],
    )
    return Y, M, N, D


def jac(t):
    rows = []

    for i in range(31):
        # Degree in one source variable <= 6.
        val = [0] * 31
        for h, w in [(1, 45), (2, -9), (3, 1)]:
            pos = t[:]
            neg = t[:]
            pos[i] += h
            neg[i] -= h
            val = [
                x + w * (a - b)
                for x, a, b in zip(val, circuit(pos)[0], circuit(neg)[0])
            ]
        assert all(x % 60 == 0 for x in val)
        rows.append([x // 60 for x in val])
    return sy.Matrix(rows).det(method="domain-ge")


def sign_sample(t):
    _, M, N, _ = circuit(t)
    q = t[20]
    V = t[21] - q * t[10]
    uv = (t[0] - M[14] + 2 * t[8]) * (t[1] - M[13] + 2 * t[9])
    Z = N[:]
    Z[0] = F(-t[25], 2 * q)
    h = rev_div(Z[::-1], M[::-1], 13)
    H = sy.Matrix([[2 * h[i + j - 3] if i + j >= 3 else 0 for j in W] for i in W]).det()
    vals = []
    for i in range(5):
        p = t[:]
        p[19] += i
        vals.append(jac(p))
    A, B, C, D, E = vals
    g = sy.Integer(D - 3 * C + 3 * B - A) / 6
    assert E - 4 * D + 6 * C - 4 * B + A == 0
    if H and q * V * uv:
        return g / (H * q**5 * V**2 * uv**2 * 2**19)


def potential(Y, Z):
    # For Z^(2k+1) Y^(1/2-k) take the term at infinity at depth 29-8k.
    roots = formal_sqrt(Y, 29)
    A = Z[::-1]
    Z2 = mul(A, A)
    invsquare = rev_div([1], Y[::-1], 29)
    answer = 0
    for k, c in enumerate([F(2), F(1, 3), F(-1, 20), F(1, 56)]):
        d = 29 - 8 * k
        answer += c * sum(x * y for x, y in zip(A, roots[: d + 1][::-1]))
        if k != 3:
            A = mul(A, Z2)[: d - 7]
            roots = mul(roots, invsquare)[: d - 7]
    return answer


def potential_test(t):
    Y, M, N, D = circuit(t)
    Z = N[:]
    Z[0] = F(-t[25], 2 * t[20])
    q = Z[12]
    a, b = t[8:10]
    x, y, z = M[14], M[13], M[11]
    n = [2 * a * b * q, -b * q, -a * q, q]
    # Change the root constant while keeping R fixed.
    S = formal_sqrt(Y, 16)[::-1]

    def B(n):
        u, v, w, q = n
        return q * q * (u + x * v + y * w) + F(z, 3) * q**3 + 2 * q * v * w

    for sign in (1, -1):
        Y1 = add(Y, sm(2 * sign, S), [1])
        for j, k in zip([8, 6, 5, 3], [4, -3, 2, 7]):
            Y1[j] += k
        assert potential(Y1, Z) - potential(Y, Z) == sum(
            a * b for a, b in zip(n, [4, -3, 2, 7])
        ) - sign * B(n)
    args = sy.symbols("n8 n6 n5 n3")
    assert [sy.diff(B(args), entry).subs(dict(zip(args, n))) for entry in args] == [
        q * q * r
        for r in (1, x - 2 * a, y - 2 * b, z - 2 * a * y - 2 * b * x + 6 * a * b)
    ]
    h = rev_div(Z[::-1], M[::-1], 13)
    H = sy.Matrix([[2 * h[i + j - 3] if i + j >= 3 else 0 for j in W] for i in W])
    inv = sy.Matrix([[i**j for j in range(8)] for i in range(8)]).inv()
    lam = F(t[26]) - F(t[21] * t[25], q)
    for w in [[int(i == j) for i in range(13)] for j in W] + [
        [1, 2, 1, 3, -2, 0, 4, 0, -5, 0, 0, 0, 0]
    ]:
        coeff = inv * sy.Matrix([potential(Y, add(Z, sm(k, w))) for k in range(8)])
        v = sy.Matrix([w[i] for i in W])
        assert coeff[1] == 0
        assert 2 * coeff[2] == (v.T * H * v)[0]
    for j, c in zip(
        (7, 9, 10, 12),
        (1, D[6] - x, D[5] - y, D[3] - x * D[5] - y * D[6] + 2 * x * y - z),
    ):
        coeff = inv * sy.Matrix([potential(Y, add(Z, [0] * j + [k])) for k in range(8)])
        assert coeff[1] == lam * c
    print("septic, full gradient including the cone normal, cubic, Hessian OK")


def sample(x, seed):
    Y, M, N, D = circuit(x)
    q = x[20]
    z = N[:]
    z[0] = F(-x[25], 2 * q)
    high = add(Y, mul(z, z))
    aug = formal_sqrt(high, 29)
    assert list(reversed(aug[:17])) == M
    low = [0] * 16
    ell = F(x[26]) - F(x[21] * x[25], q)
    for i in [3, 5, 6, 7, 8, *range(9, 16)]:
        low[i] = high[i] - mul(M, M)[i]
        assert low[i] == ell * (D[i] if i < len(D) else 0)
    assert all(aug[17 + i] == 0 for i in W)
    jac_ratio = sign_sample(x)
    if jac_ratio is None:
        return
    assert jac_ratio == -1
    s, t = sy.symbols("s t")
    grid = {}
    # s is an increment of M0, t an increment of the octic readout.
    for j in range(4):
        for i in range(4 - j):
            a = x[:]
            a[19] += i
            a[26] += j
            grid[i, j] = jac(a)

    def coeff(a, b):
        return sum(
            comb(a, i) * comb(b, j) * (-1) ** (a + b - i - j) * grid[i, j]
            for i in range(a + 1)
            for j in range(b + 1)
        )

    C = sy.expand(
        sum(
            coeff(i, j)
            * sy.expand_func(sy.binomial(s, i))
            * sy.expand_func(sy.binomial(t, j))
            for i, j in grid
        )
    )
    for i, j in [(4, 2), (-2, 3)]:
        a = x[:]
        a[19] += i
        a[26] += j
        assert C.subs({s: i, t: j}) == jac(a)
    d = sy.Poly(sy.discriminant(C, s), t)
    print(
        "seed",
        seed,
        "det ratio",
        jac_ratio,
        "discriminant",
        d.degree(),
        d.gcd(d.diff()).degree(),
        "real branch points",
        d.count_roots(-sy.oo, sy.oo),
    )
    assert d.degree() == 6 and d.gcd(d.diff()).degree() == 0
    assert d.count_roots(-sy.oo, sy.oo) == seed
    return C


if __name__ == "__main__":
    t = [
        -2,
        -2,
        -1,
        -1,
        1,
        -2,
        1,
        -1,
        3,
        1,
        -2,
        3,
        2,
        -2,
        -2,
        -2,
        1,
        3,
        2,
        3,
        2,
        2,
        2,
        2,
        2,
        -2,
        -2,
        3,
        -1,
        -2,
        2,
    ]
    u = [
        1,
        2,
        2,
        3,
        -1,
        -1,
        -1,
        2,
        -1,
        -2,
        1,
        -1,
        -1,
        -1,
        -1,
        1,
        -1,
        -2,
        -1,
        -1,
        3,
        -2,
        2,
        3,
        1,
        -2,
        3,
        -2,
        1,
        1,
        3,
    ]
    for v, k in [(t, 2), (u, 4)]:
        potential_test(v)
        C = sample(v, k)
        assert C is not None
        a, b, c, d, f = v[:5]

        def guard(i, j, a=a, b=b, c=c):
            return c - a * j - b * i + 2 * i * j

        assert guard(*v[8:10]) and guard(d - a, f - b)
        print("content and primitive cubic", sy.primitive(C))
