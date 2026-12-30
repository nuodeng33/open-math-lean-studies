"""Exact integer checks for the arithmetic in the sevenfold-cover example."""

from itertools import product


def mul(x, y):
    out = [0, 0, 0]
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            out[(i + j) % 3] += (1 if i + j < 3 else -1) * a * b
    return tuple(out)


def add(*xs):
    return tuple(map(sum, zip(*xs)))


def scalar(c, x):
    return tuple(c * v for v in x)


def action(j):
    return tuple((1 if j < 3 else -1) * int(k == j % 3) for k in range(3))


def det(x):
    a, b, c = x
    return a**3 - b**3 + c**3 + 3 * a * b * c


def data(row):
    assert sum(row) == 18
    expo = sum(a * n for a, n in enumerate(row, 1))
    assert expo % 7 == 0
    zs, ws = [], []
    for b in (1, 3, 2):
        zs.append(row[b - 1] - row[6 - b])
        w = sum(n * (7 - 2 * ((a * b) % 7)) for a, n in enumerate(row, 1))
        assert w % 7 == 0
        ws.append(w // 7)
    assert len(set(map(abs, ws))) == 3 and min(map(abs, ws)) > 0
    assert max(map(abs, ws)) <= 12
    return expo, tuple(zs), tuple(ws), det(zs)


def check():
    rows = [(4, 11, 3, 0, 0, 0), (0, 0, 8, 0, 7, 3), (1, 0, 0, 11, 4, 2)]
    values = list(map(data, rows))
    assert values == [
        (35, (4, 3, 11), (8, -6, -2), 1764),
        (77, (-3, 8, -7), (-4, 8, -6), -378),
        (77, (-1, -11, -4), (-4, -2, 8), 1134),
    ]
    z = [x[1] for x in values]
    assert [a - b + c for a, b, c in z] == [12, -18, 6]
    assert [(b - 2 * c) % 3 for a, b, c in z] == [2, 1, 0]
    Y = (1, -1, 1)
    for u, v in [((1, 1, 0), (1, -2, -3)), (scalar(3, Y), scalar(2, Y))]:
        assert add(mul(z[0], u), mul(z[1], v)) == (0, 0, 0)
    assert add(Y, mul((2, -1, 0), (1, 1, 0))) == (3, 0, 0)
    good = [
        t
        for t in product(range(6), repeat=3)
        if add(*(mul(u, action(j)) for u, j in zip(z, t))) == (0, 0, 0)
    ]
    assert good == [(j, j, j) for j in range(6)]
    print("Verified 3 branch tables, 2 pair relations and 216 minimal words.")
    print("Surviving exponents:", good)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O for the checks.")
    check()
