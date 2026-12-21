"""MF25. Exact independent checks for SIX-HOLDER.md. Python standard library."""

from itertools import combinations_with_replacement

P = 1009
CHARTS = {
    "A": ((8, 4), (12, 4), (16, 16)),
    "B": ((8, 4), (12, 8), (20, 12)),
    "C": ((8, 4), (12, 12), (24, 8)),
}


def strict_paths(old=(0, 1), path=(), cost=7):
    """Cost counts parameters of a monic output, including its seven lower slots."""
    if len(path) == 6:
        if old[-1] == 32:
            if old[:5] == (0, 1, 2, 4, 8):
                levels = [1] * 5
                for a, b in path[3:]:
                    i, j = old.index(a), old.index(b)
                    levels.append(max(levels[: i + 1]) + max(levels[: j + 1]))
                if max(levels) <= 4:
                    cost = min(cost, 31)
            yield path, cost
        return
    for b, a in combinations_with_replacement(old[1:], 2):
        if not old[-1] < a + b <= 32:
            continue
        i, j = old.index(a), old.index(b)
        cutoff = max([a + d for d in old[1:j]] + [b + d for d in old[1:i]], default=-1)
        add = min(i + j - 2, sum(d not in old for d in range(cutoff + 1)))
        if old == (0, 1, 2, 4, 6) and a == b == 6:
            add = min(add, 5)
        yield from strict_paths(old + (a + b,), path + ((a, b),), cost + add)


def determinant(matrix):
    rows = [list(row) for row in matrix]
    n = len(rows)
    assert all(len(row) == n for row in rows)
    result = 1
    for i in range(n):
        hit = next((k for k in range(i, n) if rows[k][i] % P), None)
        if hit is None:
            return 0
        if i != hit:
            rows[hit], rows[i] = rows[i], rows[hit]
            result = -result
        result = result * rows[i][i] % P
        inv = pow(rows[i][i], -1, P)
        for k in range(i + 1, n):
            factor = rows[k][i] * inv % P
            for j in range(i, n):
                rows[k][j] = (rows[k][j] - factor * rows[i][j]) % P
    return result


# Integer dual numbers u + v epsilon indexed by powers of X.
# Only the determinant and the inverse entry use modular arithmetic.
def add(left, right):
    ans = dict(left)
    for d, (u, v) in right.items():
        a, b = ans.get(d, (0, 0))
        ans[d] = (a + u, b + v)
    return ans


def mul(left, right):
    ans = {}
    for i, (u, v) in left.items():
        for j, (a, b) in right.items():
            c, d = ans.get(i + j, (0, 0))
            ans[i + j] = (c + u * a, d + v * a + u * b)
    return ans


def evaluate(chart, params, tangent):
    weights = []

    def slot(weight):
        j = len(weights)
        weights.append(weight)
        return {0: (params[j], int(j == tangent))}

    def power(d):
        return {d: (1, 0)}

    t = slot(1)
    q = add(power(4), mul(t, power(3)))
    r = add(power(8), mul(add(t, t), power(7)))
    for d in (6, 5, 3):
        r = add(r, mul(slot(8 - d), power(d)))
    old = {0: power(0), 1: power(1), 2: power(2), 4: q, 8: r}

    def factor(top):
        out = old[top]
        for d, poly in old.items():
            if 0 < d < top:
                out = add(out, mul(slot(top - d), poly))
        return out

    for a, b in CHARTS[chart]:
        old[a + b] = mul(factor(a), factor(b))
    out = old.pop(32)
    for d, poly in old.items():
        out = add(out, mul(slot(32 - d), poly))
    assert len(weights) == 32 and weights[0] == 1 and min(weights[1:]) == 2
    assert max(out) == 32 and out[32] == (1, 0)
    assert out[31] == (8 * params[0], 8 * int(tangent == 0))
    return [out.get(d, (0, 0)) for d in range(32)]


def seed(chart):
    z, params = 1, []
    for _ in range(32):
        z = (73 * z + 37) % P
        params.append(z % 17 - 8)
    params[25:28] = [0, 0, {"A": 46, "B": 20, "C": 40}[chart]]
    assert params[0] == 0
    return params


def check(chart, params):
    jac = []
    for j in range(32):
        result = evaluate(chart, params, j)
        jac.append([v for _, v in result])
    assert all(result[i][0] == 0 for i in [0, 1, 2, 31])
    jac = list(zip(*jac))
    det = determinant(jac)
    jac[3] = [int(i == 1) for i in range(32)]
    minor = determinant(jac)
    assert det and minor
    return det, minor, minor * pow(det, -1, P) % P, result[30][0]


def main():
    paths = list(strict_paths())
    survivors = {path for path, cost in paths if cost >= 32}
    assert len(paths) == 20
    assert survivors == {((1, 1), (2, 2), (4, 4)) + path for path in CHARTS.values()}
    print("Strict histories: 20, three survive.")
    for name in CHARTS:
        row = check(name, seed(name))
        assert (
            row
            == {
                "A": (892, 183, 490, 2),
                "B": (766, 6, 137, -5),
                "C": (462, 334, 372, -5),
            }[name]
        )
        print(name, row)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Please enable assertions")
    main()
