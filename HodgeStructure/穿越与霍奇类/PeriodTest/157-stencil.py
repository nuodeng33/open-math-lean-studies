"""Sparse integer check of the fixed seven-dimensional stencil from note 157."""
entries = {
    "A": [[2,1,1],[4,3,1],[5,4,1],[6,5,1],[7,6,1]],
    "v": [[1,2,1],[2,7,1],[4,2,1],[6,7,1]],
    "b": [[1,3,-1],[2,1,1],[2,4,-1],[4,3,1],[5,4,1],[6,1,-1],[6,5,1],[7,2,-1],[7,6,1]],
    "d": [[3,1,1],[4,1,-1],[4,2,1],[5,2,-1]],
    "g": [[1,2,1],[1,5,-1],[2,6,-1],[2,7,1],[3,1,-1],[4,1,1],[4,5,-1],[5,2,1],[5,6,-1]],
    "h": [[1,7,1],[2,7,-1],[3,2,-1],[4,2,1]]
}


def table(terms):
    rows = [[0] * 7 for _ in range(7)]
    for i, j, c in terms:
        rows[i - 1][j - 1] += c
    return rows


def plus(x, y, sign=1):
    return [[a + sign * b for a, b in zip(xx, yy)] for xx, yy in zip(x, y)]


def times(x, y):
    return [[sum(a*b for a, b in zip(xx, yy)) for yy in zip(*y)] for xx in x]


def bracket(x, y):
    return plus(times(x, y), times(y, x), -1)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    A, v, b, d, g, h = (table(entries[k]) for k in ("A", "v", "b", "d", "g", "h"))
    zero = table([])
    assert bracket(A, b) == zero
    assert plus(bracket(d, A), times(b, v)) == zero
    assert bracket(g, A) == times(v, b)
    assert h == plus(times(g, v), times(v, d), -1)
    diag = plus(plus(times(d, A), times(g, A)), times(b, v))
    assert [diag[i][i] for i in range(7)] == [1, 0, 0, -1, -1, 0, 0]
    power, cross = table([(i, i, 1) for i in range(1, 8)]), zero
    for _ in range(7):
        power, cross = times(A, power), plus(times(v, power), times(A, cross))
    assert power == cross == zero
    print("All seven-dimensional identities passed.")
