"""Independent reverse check of the exact square charts, standard Python."""

from math import factorial, prod

import delayed_forward as df

P = 257


def construct(chart):
    seed = 1
    n = 0

    def line(data):
        nonlocal seed, n
        h, coeffs = data
        entries = []
        for i in coeffs:
            seed = seed * 48271 % 2147483647
            entries.append((i, seed % P, n))
            n += 1
        return h, entries

    ops = []
    labels = [0]
    for j, (left, right, sub) in enumerate(chart()[0], 1):
        z = j
        ops.append((line(left), line(right), z, sub))
        labels.append(z)
    _, out = line((None, labels))
    return labels, ops, out, n


def reverse(data, x):
    labels, ops, out, n = data
    J = [0] * n + [1]
    val = {labels[0]: x}

    def value(F):
        head, items = F
        return (val[head] + sum(c * val[j] for j, c, _ in items)) % P

    tape = []
    for A, B, z, sub in ops:
        a, b = value(A), value(B)
        val[z] = (a * b - val.get(sub, 0)) % P
        tape.append((a, b, A, B, z, sub))
    adj = {d: c for d, c, _ in out}
    y = sum(c * val[d] for d, c, _ in out) % P
    for d, _, i in out:
        J[i] = val[d]
    for a, b, A, B, z, sub in reversed(tape):
        if sub is not None:
            adj[sub] -= adj[z]
        for (head, items), k in ((A, b), (B, a)):
            h = adj[z] * k % P
            adj[head] += h
            for j, c, i in items:
                adj[j] += c * h
                J[i] = h * val[j] % P
    return y, J


def determinant(M):
    d = 1
    for j in range(len(M)):
        k = next(i for i in range(j, len(M)) if M[i][j])
        if k != j:
            M[j], M[k] = M[k], M[j]
            d = -d
        d = d * M[j][j] % P
        s = pow(M[j][j], -1, P)
        u = [v * s % P for v in M[j][j:]]
        for r in M[j + 1 :]:
            v = r[j]
            if v:
                r[j:] = [(a - v * b) % P for a, b in zip(r[j:], u)]
    return d


def evaluate(poly, x):
    y = 0
    for c in reversed(poly):
        y = (x * y + c) % P
    return y


def check(chart, expected):
    data = construct(chart)
    _, jets = df.calculate(chart)
    r = data[-1]
    matrix = []
    for x in range(r + 1):
        y, row = reverse(data, x)
        if [y] + row != [evaluate(a, x) for a in jets]:
            raise ArithmeticError(("derivative mismatch", x))
        matrix.append(row)
    d = determinant(matrix)
    v = prod(factorial(i) % P for i in range(1, r + 1)) % P
    actual = d * pow(v, -1, P) % P
    if actual != expected or df.square_determinant(jets[1:]) != actual:
        raise ArithmeticError(("determinant mismatch", actual, expected))
    print(
        "gates",
        len(chart()[0]),
        "degree",
        r,
        "evaluation det",
        d,
        "Vandermonde",
        v,
        "coefficient det",
        actual,
        "all entries matched",
    )


if __name__ == "__main__":
    for chart, d in [(df.thirteen, 256), (df.fourteen, 96), (df.fifteen, 242)]:
        check(chart, d)
    df.P = 3
    _, jet = df.calculate(df.thirteen, start=287)
    if df.square_determinant(jet[1:]) != 1 or jet[0][-1] != 2:
        raise ArithmeticError("small-field cross-check")
    print("gates 13 mod 3 seed 287 leading 2 determinant 1")
    print("PASS")
