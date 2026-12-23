"""A second homogeneous test for bad pure shapes, using a directional determinant."""

from functools import cache
from itertools import combinations, permutations

from flint import nmod_mat, nmod_mpoly_ctx

prime = 65537
ring = nmod_mpoly_ctx.get(("e", "d", "c", "b", "a"), prime)
e, d, c, b, a = ring.gens()
# t^11 modulo t^5+a t^4+b t^3+c t^2+d t+e by repeated shifts.
coeff = [ring.constant(1)] + [ring.constant(0)] * 4
for _ in range(11):
    coeff = [
        v - g * coeff[4] for v, g in zip([0] + coeff[:4], ring.gens(), strict=True)
    ]
_, l, s, r, f = coeff
S2 = 2 * s + a * r
L8 = 8 * l + 4 * b * r - 3 * a * a * r - 6 * a * S2
derivatives = [[t.derivative(i) for i in range(5)] for t in [L8, S2, r, f]]


@cache
def minor(cols, rows):
    result = ring.constant(0)
    for Q in permutations(cols):
        t = ring.constant(1)
        for i, j in zip(rows, Q, strict=True):
            t *= derivatives[i][j]
        m = sum(int(x > y) for x, y in combinations(Q, 2))
        result += (-1) ** m * t
    return result


def minors(n):
    return [
        minor(B, C)
        for B in combinations(range(5), n)
        for C in combinations(range(4), n)
    ]


def grad():
    # Cofactors of the first row in reversed order. Mz=(det,0,0,0).
    cols = (0, 1, 2, 3)
    z = [(-1) ** k * minor(tuple(j for j in cols if j != k), (1, 2, 3)) for k in cols]
    L = minor(cols, (0, 1, 2, 3))
    assert [
        sum(s * t for s, t in zip(row[:4], z, strict=True)) for row in derivatives
    ] == [L, 0, 0, 0]
    return sum(v * L.derivative(i) for i, v in enumerate(z))


@cache
def exp(w, h):
    if len(w) == 1:
        return [(h // w[0],)] if h % w[0] == 0 else []
    return [(j, *t) for j in range(h // w[0] + 1) for t in exp(w[1:], h - j * w[0])]


def test(arr, order, cut):
    weights = (5, 4, 3, 2, 1)[: 5 - cut]
    cols = {m: i for i, m in enumerate(exp(weights, order))}
    mat = []
    for g in arr:
        terms = [
            (tuple(int(t) for t in m[: len(weights)]), int(v))
            for m, v in g.terms()
            if not (cut and m[4])
        ]
        if not terms:
            continue
        degrees = {
            sum(x * y for x, y in zip(w, weights, strict=True)) for w, _ in terms
        }
        assert len(degrees) == 1
        k = degrees.pop()
        if k > order:
            continue
        for t in exp(weights, order - k):
            row = [0] * len(cols)
            for w, v in terms:
                key = tuple(x + y for x, y in zip(w, t, strict=True))
                row[cols[key]] = v
            mat.append(row)
    z = nmod_mat(mat, prime).rank()
    print(
        "test", cut, order, "rows", len(mat), "cols", len(cols), "rank", z, flush=True
    )
    assert z == len(cols)


def main():
    assert all(prime % j for j in range(2, 257))
    h = grad()
    I4 = minors(4)
    print("directional equation, number of monomials", len(h))
    test([f] + minors(3), 30, 0)
    assert any(q(0, 1, 0, 0, 0) for q in minors(3))
    test([f, *I4, b**3 + 5 * c**2], 60, 1)
    test([f, *I4, h], 60, 1)
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError
    main()
