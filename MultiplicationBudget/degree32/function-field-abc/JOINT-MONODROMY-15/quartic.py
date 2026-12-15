"""Exact checks of the quartic coefficient test. No full eliminants are built."""

from fractions import Fraction as Q
from itertools import product
from math import comb, prod

if not __debug__:
    raise RuntimeError("Enable assertions")


def vec_add(a, b, scale=1):
    return [x + scale * y for x, y in zip(a, b, strict=True)]


def square(a):
    b = [0] * (2 * len(a) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(a):
            b[i + j] += x * y
    return b


def mass(x):
    return sum(t * t for t in x)


def parents(terms):
    """Attach each nonzero multi-index by erasing one copy of its first variable."""
    edges = {}
    for a in terms:
        while any(a) and a not in edges:
            j = next(i for i, x in enumerate(a) if x)
            b = list(a)
            b[j] -= 1
            edges[a] = (tuple(b), j)
            a = tuple(b)
    return edges


def scaled(x, v):
    return [x * y for y in v]


def chart(y, r, u, v, errors=None):
    """Coefficients in increasing powers of the first binary variable."""
    n = len(u) - 1
    unit = [comb(n, j // 2) if not j % 2 else 0 for j in range(2 * n + 1)]
    zero = [0] * len(unit)
    base = (0,) * len(y)
    assert len(v) == len(u)
    edges = parents(r)
    values = {a: r.get(a, zero) for a in [base, *edges]}
    if errors:
        for a, delta in errors.items():
            assert a in edges
            values[a] = vec_add(values[a], delta)
    order = sorted(edges, key=sum, reverse=True)
    for a in order:
        parent, j = edges[a]
        values[parent] = vec_add(values[parent], values[a], y[j])
    target = vec_add(vec_add(unit, square(u)), square(v))
    values[base] = target
    residual = {a: vec_add(t, r.get(a, zero), -1) for a, t in values.items()}
    for a, (parent, j) in edges.items():
        residual[parent] = vec_add(residual[parent], values[a], -y[j])

    def mon(a):
        return prod(z**k for z, k in zip(y, a, strict=True))

    def total(d):
        q = zero
        for a, b in d.items():
            q = vec_add(q, scaled(mon(a), b))
        return q

    true = total(r)
    delta = vec_add(target, true, -1)
    assert total(residual) == delta
    cost = sum(map(mass, residual.values()))
    assert mass(delta) <= cost * sum(mon(a) ** 2 for a in residual)
    return (16 * mass(y) - 1) ** 2 + Q(8, 7) * cost, true


def example():
    # One chart F(x)=-x^2, q=x, so 4*(Q^2+y) is an exact relation.
    r = {(0,): [0, 0, 4], (1,): [4, 0, 0]}
    y = [Q(1, 4)]
    cost, h = chart(y, r, [0, Q(7, 4)], [0, 0])
    assert cost == Q(1, 224) and h == [1, 0, 4]
    # H=1+4Q^2 is strictly positive. The opposite target has a real root.
    for c, d in product(range(-3, 4), repeat=2):
        e = {(1,): [Q(c, 3), Q(d, 5), Q(c * d, 7)]}
        cost, h = chart([-y[0]], r, [c, d], [d, c], e)
        assert h == [-1, 0, 4] and cost >= 1
    # A projected root at infinity must also block a witness.
    cost, _ = chart(y, {(0,): [1, 0, 0]}, [0, 0], [0, 0])
    assert cost >= 1
    return Q(1, 224)


def regression():
    count = 0
    for n in range(1, 5):
        for y in ([Q(1, 4), 0], [0, Q(-1, 4)], [Q(1, 7), Q(1, 5)]):
            r = {
                (a, b): [Q((11 * a + 17 * b + j) % 13 - 6, 7) for j in range(2 * n + 1)]
                for a, b in product(range(5), repeat=2)
                if 2 * a + 3 * b <= 11
            }
            e = {a: [Q(j - sum(a), 61) for j in range(2 * n + 1)] for a in parents(r)}
            cost, _ = chart(y, r, list(range(n + 1)), [1] * (n + 1), e)
            assert cost >= 0
            count += 1
    return count


if __name__ == "__main__":
    print("Rational cost on an omitted half-line:", example())
    print("Exact multivariate error contractions:", regression())
    print("Covered-target tests including infinity:", 50)
