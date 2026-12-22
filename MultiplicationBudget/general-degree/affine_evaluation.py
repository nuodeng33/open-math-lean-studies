"""Exact evaluation check of the two orbit charts, Python 3 standard library.

The differential is computed by finite differences on integer circuit
evaluations. Bareiss determinants are divided by the Vandermonde determinant
of the nodes to recover the determinant in ascending coefficient order.
"""

from math import comb, factorial, prod


def registers_a(x):
    x2 = x * x
    x3 = x * x2
    h = x3 * (x3 - 2 * x)
    x8 = (h + 4 * x2) * x2 + 2 * h
    x9 = x * x8
    x10 = x2 * x8
    return [1, x, x2, x3, h, x8, x9, x10]


def registers_b(x):
    x2 = x * x
    x4 = x2 * x2
    x6 = x2 * x4
    l = x6 * (x2 + x)
    p = x * l - l
    q = x * p + l
    return [1, x, x2, x4, x6, l, p, q]


def lin(weights, values):
    assert len(weights) == len(values)
    return sum(u * v for u, v in zip(weights, values))


# Coefficients of C, then G's low terms, F's low terms and translation.
# Consequently derivatives in G's slots are F times old inputs.
pa = (
    [0, 0, 1089, 0, 65, -48, 0, -84]
    + [33, -8, -1, -2, 2, -2]
    + [-33, -8, 1, -2, 2, 2]
    + [0]
)


def gate_a(x, p):
    v = registers_a(x + p[20])
    g = v[7] + lin(p[8:14], v[1:7])
    f = v[7] + lin(p[14:20], v[1:7])
    return f * g + lin(p[:8], v)


def seed_values():
    seed = 1
    for _ in range(32):
        seed = 48271 * seed % 2147483647
        yield seed % 7 - 3


# Coefficients of the two first factors, the first readout, N and C.
pb = (
    [3, -3, 2, 1, -2]
    + [-3, -3, 3, 1]
    + [1, -1, -1, 0, 2, 2, 1, 3]
    + [-2, -3, -1, -2, -2, -3, -1]
    + [3, 0, -3, -1, -1, -1, -1, 1]
    + [0, 1]
)
assert pb[:32] == list(seed_values())


def first_b(v, p):
    f = v[6] + lin(p[:5], v[1:6])
    g = v[5] + lin(p[5:9], v[1:5])
    return f * g + lin(p[9:17], v)


def gate_b(x, p):
    v = registers_b(p[33] * x + p[32])
    m = first_b(v, p)
    h = lin(p[17:24], v[1:])
    return (m + h) * (m - h) + lin(p[24:32], v)


def exact(a, b):
    q, r = divmod(a, b)
    assert r == 0
    return q


def det(rows):
    rows = [row[:] for row in rows]
    n = len(rows)
    assert all(len(row) == n for row in rows)
    prev = sign = 1
    for j in range(n - 1):
        pivot = next((i for i in range(j, n) if rows[i][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            rows[pivot], rows[j] = rows[j], rows[pivot]
            sign = -sign
        d = rows[j][j]
        for i in range(j + 1, n):
            for h in range(j + 1, n):
                rows[i][h] = exact(d * rows[i][h] - rows[i][j] * rows[j][h], prev)
        prev = d
    return sign * rows[-1][-1]


def jac(fn, p, d, affine, scale=None):
    # Each nonaffine parameter has degree at most two individually.
    # For affine directions use degree d interpolation. Only the derivative
    # at scale 1 is required for the monic normalization a^(-d).
    def derivative(x, j):
        half = (d + 1) // 2 if j in affine else 1

        def value(delta):
            u = p[:]
            u[j] += delta
            return fn(x, u)

        fac = factorial(half)
        full = sum(
            (-1) ** (h + 1)
            * comb(2 * half, half - h)
            * (fac // h)
            * (value(h) - value(-h))
            for h in range(1, half + 1)
        )
        return exact(full, fac * comb(2 * half, half)) - (
            d * value(0) if j == scale else 0
        )

    return [[derivative(x, j) for j in range(len(p))] for x in range(d)]


def coeffdet(rows):
    return exact(det(rows), prod(factorial(i) for i in range(len(rows))))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions")
    for x in range(-12, 13):
        assert registers_a(x) == [1, x, x**2, x**3, x**6 - 2 * x**4, x**8, x**9, x**10]
        assert registers_b(x) == [
            1,
            x,
            x**2,
            x**4,
            x**6,
            x**8 + x**7,
            x**9 - x**7,
            x**10 + x**7,
        ]
        assert gate_a(x, pa) == x**20
    print("Both six-gate prefix identities and A monomial center verified.")
    a = jac(gate_a, pa, 20, {20})
    aminors = [coeffdet([row[:j] + row[j + 1 :] for row in a]) for j in range(len(pa))]
    print("A signed 20 by 20 determinants in parameter omission order", aminors)
    assert aminors[20] == 0 and aminors[16] == -378880
    j = coeffdet(jac(lambda x, p: first_b(registers_b(x), p), pb[:17], 17, set()))
    d = coeffdet(jac(gate_b, pb, 34, {32, 33}, 33))
    print("B actual first, second monic chart determinants", j, d)
    assert (j, d) == (-6, -228851587177512960)
    # Reorder to first readout, first/second factor and remaining parameters.
    # Moving eight columns over nine carries positive sign. Remove factors 2
    # on 17 columns of M and -2 on seven of N for the simplified chart.
    print("B determinants in reduced convention", j, exact(d, -(2**24)))
    print("PASS")
