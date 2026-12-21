"""Exact Jacobian witnesses and the Khan sieve at 7, 8 and 9 products.

Python 3, no third-party modules. See KHAN-BORDER.md.
"""

import khan_sieve

PRIME = 101
BASE = ((0, 0), (1, 1), (2, 2))
TWELVE = BASE + ((3, 2),)
FOURTEEN = TWELVE + ((4, 1),)
CHARTS = {
    (7, 42): FOURTEEN + ((5, 5), (6, 5)),
    (7, 44): TWELVE + ((4, 4), (4, 4), (6, -5)),
    (8, 56): FOURTEEN + ((5, 5), (5, 5), (7, 7)),
    (9, 72): BASE + ((3, 0), (4, 4), (4, 4), (6, 6), (6, 6), (8, 8)),
}


def add(a, b):
    c = [0] * max(len(a), len(b))
    for v in (a, b):
        for i, x in enumerate(v):
            c[i] = (c[i] + x) % PRIME
    return c


def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] = (c[i + j] + x * y) % PRIME
    return c


def weights(seed):
    while True:
        seed = (97 * seed + 23) % 1009
        yield seed % 7 - 3


def jacobian(chart, seed):
    values = [[0, 1]]
    source = weights(seed)
    gates = []

    def factor(j):
        # The special -5 designates Y_6 - Y_5 + lower terms.
        base = [next(source) for _ in range(abs(j))]
        coeffs = base + ([1] if j >= 0 else [-1, 1])
        value = [0]
        for w, v in zip(coeffs, values):
            value = add(value, mul([w], v))
        return coeffs, value

    for a, b in chart:
        (u, f), (v, g) = factor(a), factor(b)
        gates.append((a, b, u, v, f, g))
        values.append(mul(f, g))

    # Free linear readout. R_i is the formal partial derivative
    # of the readout with respect to the current register Y_i.
    adj = [[next(source)] for _ in values]
    columns = [[1], *values]
    for i in range(len(gates), 0, -1):
        a, b, u, v, f, g = gates[i - 1]
        for j, coeffs, other in ((a, u, g), (b, v, f)):
            r = mul(adj[i], other)
            for h, scalar in enumerate(coeffs):
                adj[h] = add(adj[h], mul([scalar], r))
                if h < abs(j):
                    columns.append(mul(values[h], r))
    return columns


def rank(columns, r):
    basis = {}
    for col in columns:
        if any(col[r + 1 :]):
            raise ArithmeticError("derivative beyond target degree")
        v = col[: r + 1] + [0] * max(0, r + 1 - len(col))
        for j in range(r, -1, -1):
            if not v[j]:
                continue
            if j not in basis:
                inv = pow(v[j], PRIME - 2, PRIME)
                basis[j] = [inv * t % PRIME for t in v]
                break
            v = [(x - v[j] * y) % PRIME for x, y in zip(v, basis[j])]
    return len(basis)


def verify_lower():
    for (m, r), chart in CHARTS.items():
        columns = jacobian(chart, 11)
        k = rank(columns, r)
        print("products", m, "degree", r, "parameters", len(columns), "rank", k)
        if len(chart) != m or k != r + 1:
            raise ArithmeticError((m, r, k))


def test57():
    """A deliberately loose sieve retaining only the necessary last inequality."""
    survivors = []

    def visit(D, e, path):
        k = len(D) - 2
        h = sum(d > 57 for d in D)
        for i, a in enumerate(D[:-1]):
            for j in range(i, len(D) - 1):
                b = D[j]
                if e + i + j + h > 8:
                    break
                y = a + b
                if k == 7:
                    if a > 57 or (y > 57 and y not in D) or (y < 57 and 57 not in D):
                        continue
                    gain = 0
                    if path[-1][2] == D[0]:
                        if D[0] > 57 and y != D[0]:
                            continue
                        if (a, b, y) == path[-1]:
                            if y == 57:
                                gain = 2
                            elif y > 57 and a == b:
                                gain = 3
                    extra = max(
                        khan_sieve.forced(D, i, j, 57),
                        khan_sieve.forced(D, j, i, 57),
                        gain,
                    )
                    if e + i + j + h + extra <= 8:
                        survivors.append((D, e, path, a, b))
                    continue
                if y in D:
                    cap = a + D[2] if i == j == 1 else y - 1
                    choices = (z for z in range(3, cap + 1) if z not in D)
                else:
                    choices = (y,)
                for z in choices:
                    loss = (
                        i
                        + j
                        + max(
                            khan_sieve.forced(D, i, j, z), khan_sieve.forced(D, j, i, z)
                        )
                    )
                    loss = max(loss, 2 * k - z + sum(d < z for d in D))
                    if e + loss + h <= 8:
                        visit(
                            tuple(sorted((*D, z), reverse=True)),
                            e + loss,
                            path + ((a, b, z),),
                        )

    for D, e in khan_sieve.START:
        visit(D, e, ())
    expected = [
        (
            (32, 25, 16, 12, 8, 4, 2, 1, 0),
            7,
            ((8, 8, 16), (8, 8, 12), (16, 16, 32), (16, 16, 25)),
            32,
            25,
        )
    ]
    if survivors != expected:
        raise ArithmeticError(survivors[:3])


def verify_upper():
    for m, bound in ((7, 44), (8, 56), (9, 72)):
        for r in range(bound + 1, m * m):
            if (m, r) == (8, 57):
                test57()
                continue
            khan_sieve.test(m, r)
        print("products", m, "sieve above", bound, "PASS")


if __name__ == "__main__":
    verify_lower()
    verify_upper()
