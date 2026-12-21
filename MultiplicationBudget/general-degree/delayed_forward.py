"""Explicit square coefficient Jacobians for 13, 14 and 15 real products.

Only standard Python is required. Index 0 denotes X. Each line is a
head index followed by the indices with independent free coefficients.
Each gate has two lines and optionally an earlier product to subtract.
"""

from math import prod

P = 257


def thirteen():
    ceilings = [1, 2, 4, 5, 10]
    gates = [
        ((0, ()), (0, ()), None),
        ((1, ()), (1, ()), None),
        ((2, (1,)), (0, ()), None),
        ((3, (0, 1, 2)), (3, (1, 2)), None),
    ]

    def factor(a):
        indices = tuple(ceilings.index(v) for v in sorted(ceilings) if v < a)
        return ceilings.index(a), indices

    for a, b in [(10, 5), (15, 15), (30, 30), (60, 60)]:
        left, right = factor(a), factor(b)
        old = len(ceilings)
        gates.extend([(left, right, None), (left, right, old)])
        ceilings.extend([a + b, a + b - 1])
    gates.append((factor(120), factor(30), None))
    return gates, ceilings + [150]


def fourteen():
    x = (0, ())
    q = (1, (0,))
    r = (2, (1,))
    f = (3, (0, 1, 2))
    g = (3, (1, 2))
    h = (4, tuple(range(4)))
    a = (5, (*range(5), 6))
    b = (6, tuple(range(5)))
    c = (7, (*range(7), 8))
    d = (9, (*range(9), 10, 11))
    e = (12, (*range(12), 13))
    gates = [
        (x, x, None),
        (q, (1, ()), None),
        (r, x, None),
        (f, g, None),
        (h, f, None),
        (h, f, 5),
        (a, b, None),
        (a, b, 7),
        (c, c, None),
        (c, c, 9),
        (c, c, 9),
        (d, d, None),
        (d, d, 12),
        (e, d, None),
    ]
    ceilings = [1, 2, 4, 5, 10, 15, 14, 29, 28, 58, 57, 57, 116, 115, 174]
    return gates, ceilings


def fifteen():
    x = (0, ())
    q = (1, (0,))
    r = (2, (1,))
    a = (3, (1, 2))
    b = (4, (*range(4), 5))
    c = (6, (*range(6), 7))
    d = (8, (*range(8), 9, 10))
    e = (11, (*range(11), 12))
    f = (13, (*range(13), 14))
    gates = [
        (x, x, None),
        (q, (1, ()), None),
        (r, x, None),
        (a, a, None),
        (a, a, 4),
        (b, b, None),
        (b, b, 6),
        (c, c, None),
        (c, c, 8),
        (c, c, 8),
        (d, d, None),
        (d, d, 11),
        (e, e, None),
        (e, e, 13),
        (f, d, None),
    ]
    ceilings = [1, 2, 4, 5, 10, 9, 20, 19, 40, 39, 39, 80, 79, 160, 159, 200]
    return gates, ceilings


def validate(gates, ceilings):
    """Check degree and cancellation structurally, before specializing."""
    if len(ceilings) != len(gates) + 1 or ceilings[0] != 1:
        raise ValueError("bad initialization")
    for i, (left, right, sub) in enumerate(gates, 1):
        for h, indices in (left, right):
            if not (
                0 <= h < i
                and all(0 <= j < i and ceilings[j] < ceilings[h] for j in indices)
            ):
                raise ValueError("illegal factor")
        degree = ceilings[left[0]] + ceilings[right[0]]
        if sub is not None:
            if not 1 <= sub < i or gates[sub - 1] != (left, right, None):
                raise ValueError("missing first product")
            degree -= 1
        if degree != ceilings[i]:
            raise ValueError("ceiling mismatch")


def add(a, b, s=1):
    r = list(a) + [0] * max(0, len(b) - len(a))
    for j, t in enumerate(b):
        r[j] = (r[j] + s * t) % P
    while r and not r[-1]:
        r.pop()
    return r


def mul(a, b):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for j, s in enumerate(a):
        if s:
            for k, t in enumerate(b):
                r[j + k] += s * t
    return [v % P for v in r]


def calculate(chart, start=1):
    gates, ceilings = chart()
    validate(gates, ceilings)
    n = sum(len(l[1]) + len(r[1]) for l, r, _ in gates) + len(gates) + 2
    seed, count = start, 0
    zero = [[] for _ in range(n + 1)]
    # A vector is the polynomial value followed by the n partial derivatives.
    vectors = {0: [[0, 1]] + zero[1:]}

    def line(head, labels):
        nonlocal seed, count
        v = vectors.get(head, zero)[:]
        for d in labels:
            count += 1
            seed = (seed * 48271) % 2147483647
            c = seed % P
            u = vectors[d]
            v = [add(x, y, c) for x, y in zip(v, u)]
            v[count] = add(v[count], u[0])
        return v

    for i, (l, r, sub) in enumerate(gates, 1):
        z = ceilings[i]
        left = line(*l)
        right = line(*r)
        v = [mul(left[0], right[0])]
        for j in range(1, n + 1):
            v.append(add(mul(left[j], right[0]), mul(left[0], right[j])))
        if sub is not None:
            v = [add(x, y, -1) for x, y in zip(v, vectors[sub])]
        if len(v[0]) != z + 1 or any(len(t) > z + 1 for t in v):
            raise ArithmeticError("bad register degree")
        vectors[i] = v
    out = line(None, tuple(vectors))
    if count != n - 1:
        raise ArithmeticError("parameter count")
    out[-1] = [1]  # constant readout coordinate at value zero
    return [v[0] for v in vectors.values()], out


def square_determinant(columns):
    basis = {}
    pivots = []
    for column in columns:
        v = column
        while v and len(v) - 1 in basis:
            v = add(v, basis[len(v) - 1], -v[-1])
        if not v:
            raise ArithmeticError("dependent columns")
        j = len(v) - 1
        pivots.append((j, v[-1]))
        s = pow(v[-1], -1, P)
        basis[j] = [t * s % P for t in v]
    if sorted(basis) != list(range(len(columns))):
        raise ArithmeticError("incorrect coefficient rows")
    # Columns are in parameter order; rows are ordered 0,1,...,r.
    inversions = sum(
        i > j for k, (i, _) in enumerate(pivots) for j, _ in pivots[k + 1 :]
    )
    return (-1) ** inversions * prod(t for _, t in pivots) % P


if __name__ == "__main__":
    for chart, m, r, lead, det, cross in [
        (thirteen, 13, 150, 37, 256, None),
        (fourteen, 14, 174, 73, 96, (10, 57, 114)),
        (fifteen, 15, 200, 79, 242, (9, 39, 116)),
    ]:
        V, out = calculate(chart)
        d = square_determinant(out[1:])
        if (len(V) - 1, len(out[0]) - 1, out[0][-1], len(out) - 1, d) != (
            m,
            r,
            lead,
            r + 1,
            det,
        ):
            raise ArithmeticError("certificate mismatch")
        print(
            "products",
            m,
            "degree",
            r,
            "lead",
            lead,
            "coefficients",
            r + 1,
            "determinant mod",
            P,
            d,
        )
        if cross is not None:
            i, j, minor = cross
            block = (V[i][j] * V[i + 1][j - 1] - V[i][j - 1] * V[i + 1][j]) % P
            if block != minor:
                raise ArithmeticError("difference block")
            print("minor in degrees", j, j - 1, block)
    print("PASS")
