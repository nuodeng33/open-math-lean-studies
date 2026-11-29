"""Exact first-order coefficient extraction and Gaussian elimination over F_p."""

from random import Random

P = 101
STAGES = ((2, 2), (3, 3), (4, 3), (5, 4), (6, 5))
# Row 1 (degree 4) normalizes the right factor to x² as in JL (4.14).


def add(u, v):
    return [(a + b) % P for a, b in zip(u, v)]


def scale(c, u):
    return [c * a % P for a in u]


def product(u, v):
    result = [0] * 33
    for i, a in enumerate(u):
        if a:
            for j, b in enumerate(v[:33-i]):
                result[i + j] += a * b
    return [a % P for a in result]


def jac_column(x, col):
    zero = [0] * 33
    polys = [([0]*i + [1] + [0]*(32-i), zero.copy()) for i in range(3)]
    idx = 0

    def factor(stop, constant=False):
        nonlocal idx
        f, df = polys[stop]
        if not constant:
            for k in range(1, stop):
                u, du = polys[k]
                f = add(f, scale(x[idx], u))
                df = add(df, scale(x[idx], du))
                if idx == col:
                    df = add(df, u)
                idx += 1
        return f, df

    for gate, (left, right) in enumerate(STAGES):
        f, df = factor(left)
        g, dg = factor(right, gate == 0)
        polys.append((product(f, g), add(product(df, g), product(f, dg))))
    f, df = zero.copy(), zero.copy()
    for u, du in polys:
        f = add(f, scale(x[idx], u))
        df = add(df, scale(x[idx], du))
        if idx == col:
            df = add(df, u)
        idx += 1
    assert idx == len(x)
    return f, df


def pivots(matrix):
    rows = [row.copy() for row in matrix]
    cols, det = [], 1
    for col in range(len(rows[0])):
        k = len(cols)
        pivot = next((i for i in range(k, len(rows)) if rows[i][col] % P), None)
        if pivot is None:
            continue
        if pivot != k:
            rows[k], rows[pivot] = rows[pivot], rows[k]
            det *= -1
        a = rows[k][col]
        det = det * a % P
        cols.append(col)
        for i in range(k+1, len(rows)):
            scale_i = rows[i][col] * pow(a, -1, P) % P
            rows[i] = [(x - scale_i*y) % P for x,y in zip(rows[i], rows[k])]
        if len(cols) == len(rows):
            break
    return cols, det


if __name__ == '__main__':
    rng = Random(33)
    x = [rng.randrange(1, 9) for _ in range(34)]
    cols = [jac_column(x, i)[1] for i in range(len(x))]
    which, determinant = pivots(list(map(list,zip(*cols))))
    print('params', x)
    print('rank',len(which), 'minor',which,'det mod 101',determinant)
