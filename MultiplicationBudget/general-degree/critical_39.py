"""The entire affine Jacobian and a fold in normalized history 39.

Requires python-flint. All arithmetic is exact, over Z or F_65537.
"""

from itertools import pairwise

import flint as fl

if not __debug__:
    raise RuntimeError("enable assertions")

prime = 65537
weights = [
    2,
    3,
    2,
    3,
    6,
    5,
    7,
    9,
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
    40,
    42,
    43,
    44,
    4,
    8,
    10,
    11,
    12,
    32,
    36,
    48,
]
slots = [i for i in range(55) if i not in (0, 1, 2, 4)]
assert len(weights) == len(slots) == 51
assert sum(56 - i for i in slots) - sum(weights) == 621


def chart(values, integral=False):
    """Compute the polynomial, then all derivatives by one reverse pass."""
    tape = []

    def polynomial(cs):
        if integral:
            return fl.fmpz_poly(cs)
        return fl.nmod_poly(cs, prime)

    class Node:
        def __init__(self, val, parents=()):
            self.v = val
            self.adj = polynomial([])
            self.parents = parents
            tape.append(self)

        def __add__(self, y):
            return Node(self.v + y.v, ((self, 1), (y, 1)))

        def __sub__(self, y):
            return Node(self.v - y.v, ((self, 1), (y, -1)))

        def __mul__(self, y):
            return Node(self.v * y.v, ((self, y.v), (y, self.v)))

    z = [Node(polynomial([x])) for x in values]

    def power(i):
        return Node(polynomial([0] * i + [1]))

    def row(k, basis):
        ans = z[k] * basis[0]
        for i, x in enumerate(basis[1:], 1):
            ans = ans + z[k + i] * x
        return ans

    d, e, u, v, b6, w, b5, b3 = z[:8]
    H = power(8) + u * power(6) + v * power(5) + w * power(3)
    T = (
        power(12)
        + (u + d) * power(10)
        + (v + e) * power(9)
        + (w + u * e + v * d) * power(7)
        + b6 * power(6)
        + b5 * power(5)
        + b3 * power(3)
    )
    E = [H, power(4), power(2), power(1)]
    V = [T, *E, power(0)]
    M = T + row(8, E)
    R = H + row(12, E[1:])
    N = row(15, E)
    K = row(19, E)
    A = M * M - N * N + z[23] * (R * R - K * K)
    B = M * R - N * K
    F = A + z[24] * B + row(25, V)
    G = B + row(31, V)
    Y = F * G + row(37, V)
    D = T + row(43, V[1:])
    Z = Y * D + row(48, [A, B, H])
    Z.adj = polynomial([1])
    for x in reversed(tape):
        for parent, factor in x.parents:
            parent.adj += factor * x.adj
    rows = [[int(x.adj[i]) for i in slots] for x in z]
    J = fl.fmpz_mat(rows) if integral else fl.nmod_mat(rows, prime)
    return J.transpose(), Z.v


def stream():
    seed = 1
    while True:
        seed = 48271 * seed % 2147483647
        yield seed % prime


def transform(xs, w):
    if len(xs) == 1:
        return xs
    a = transform(xs[::2], w * w % prime)
    b = transform(xs[1::2], w * w % prime)
    t = 1
    for i in range(len(a)):
        u, v = a[i], t * b[i]
        a[i] = (u + v) % prime
        b[i] = (u - v) % prime
        t = t * w % prime
    return a + b


def interpolate(n, sample):
    root = pow(3, (prime - 1) // n, prime)
    assert pow(root, n, prime) == 1 and pow(root, n // 2, prime) != 1
    vals = [sample(pow(root, i, prime)) for i in range(n)]
    return [
        fl.nmod_poly(transform(list(t), pow(root, -1, prime)), prime)
        * pow(n, -1, prime)
        for t in zip(*vals, strict=True)
    ]


source = stream()
a = [next(source) for _ in weights]
b = [next(source) for _ in weights]


def zero_line(t):
    z = a.copy()
    z[19] += t * b[19]
    return z


def integer_degree():
    # Every derivative column has degree at most three in z_19.
    vals = [chart(zero_line(i), True)[0].det() for i in range(154)]
    for _ in range(70):
        vals = [y - x for x, y in pairwise(vals)]
    assert vals[0] and len(set(vals)) == 1
    print("Integer degree in the zero-weight line:", 70)


def weighted(t):
    return [
        (c + d * pow(t, m, prime)) % prime
        for c, d, m in zip(a, b, weights, strict=True)
    ]


def gcd_test(curve, n, degree):
    def sample(t):
        values = curve(t)
        J, Z = chart(values)
        det = int(J.det())
        assert det
        vec = fl.nmod_mat(
            [[v * m % prime] for v, m in zip(values, weights, strict=True)], prime
        )
        assert J * vec == fl.nmod_mat(
            [[(56 - i) * int(Z[i]) % prime] for i in slots], prime
        )
        B = J.inv()
        deriv = sum(int(B[j, slots.index(i)]) for j, i in [(2, 6), (3, 5), (5, 3)])
        return [det, deriv * det % prime] + [
            int(B[50, k]) * det % prime for k in range(51)
        ]

    determinant, *tests = interpolate(n, sample)
    assert determinant.degree() == degree
    assert len(tests) == 52
    assert all(determinant.gcd(q).degree() == 0 for q in tests)
    print(
        curve.__name__,
        "degree",
        degree,
        "gcd 1 with gamma derivative and all 51 cofactors",
    )


def section():
    def sample(alpha):
        z = a.copy()
        z[48] = alpha
        vals = []
        for g in [0, 1, prime - 1]:
            z[50] = g
            vals.append(int(chart(z)[0].det()))
        c, x, y = vals
        return [
            (x + y - 2 * c) * pow(2, -1, prime) % prime,
            (x - y) * pow(2, -1, prime) % prime,
            c,
        ]

    A, B, C = interpolate(128, sample)
    discriminant = B * B - 4 * A * C
    assert [q.degree() for q in (A, B, C, discriminant)] == [5, 7, 9, 14]
    assert discriminant.gcd(discriminant.derivative()).degree() == 0
    assert sample(0) == [49127, 47924, 56069]
    print("Plane degrees 5,7,9. Discriminant square-free of degree 14.")


def fold():
    z = a.copy()
    z[48], z[50] = 0, 53596
    J, _ = chart(z)
    v, dim1 = J.nullspace()
    k, dim2 = J.transpose().nullspace()
    assert dim1 == dim2 == 1
    assert v[50, 0] and k[0, 0]
    v0 = [int(v[i, 0] / v[50, 0]) for i in range(51)]
    k0 = [int(k[i, 0] / k[0, 0]) for i in range(51)]
    vals = [
        chart([(x + j * u) % prime for x, u in zip(z, v0, strict=True)])[1]
        for j in range(12)
    ]
    M = fl.nmod_mat(
        [[pow(i, j, prime) for j in range(12)] for i in range(12)], prime
    ).inv()
    d2 = sum(int(M[2, j]) * q for j, q in enumerate(vals))
    val = sum(k0[i] * int(d2[r]) for i, r in enumerate(slots)) % prime
    assert val == 39447 * pow(9806, -1, prime) % prime
    print("Corank 1. Fold pairing after normalization:", val)


if __name__ == "__main__":
    integer_degree()
    gcd_test(zero_line, 256, 70)
    gcd_test(weighted, 1024, 621)
    section()
    fold()
