"""Check a full-degree coprime specialization for the A boundary argument.
Standard Python, no floating point arithmetic. Run python -B cusp.py.
"""

from fractions import Fraction as Q
from itertools import pairwise

import normal as ex

if not __debug__:
    raise RuntimeError("Keep assertions enabled")


class Cubic:
    """Taylor coefficients through order three, including the constant."""

    def __init__(self, a, b=0, c=0, d=0):
        self.v = tuple(map(Q, (a, b, c, d)))

    def __add__(self, other):
        other = lift(other)
        return Cubic(*(a + b for a, b in zip(self.v, other.v, strict=True)))

    __radd__ = __add__

    def __neg__(self):
        return Cubic(*(-a for a in self.v))

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        b = lift(other).v
        return Cubic(
            *(sum(self.v[j] * b[i - j] for j in range(i + 1)) for i in range(4))
        )

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = lift(other).v
        coefficients = []
        for i in range(4):
            y = self.v[i] - sum(coefficients[j] * b[i - j] for j in range(i))
            coefficients.append(y / b[0])
        return Cubic(*coefficients)


def lift(a):
    return a if isinstance(a, Cubic) else Cubic(a)


def direction(base):
    x = base.copy()
    x[9] = 1
    columns = []
    for j in range(11, 18):
        y = base.copy()
        y[j] += 1
        columns.append(ex.grad(y)[:7])
    return (
        [0] * 9
        + [1, 0]
        + list(ex.solve(list(zip(*columns)), [-a for a in ex.grad(x)[:7]])[0])
    )


def sample(src):
    assert not any(ex.grad(src))
    # Drop R3 (row 7). Use s (column 10) as the last output.
    kept = [i for i in range(18) if i != 7]
    jets = ex.value(src)
    matrix = [jets[i].grad for i in kept] + [[int(i == 10) for i in range(18)]]
    tangent, det = ex.solve(matrix, [0] * 17 + [1])
    assert det
    k = [det * x for x in tangent]
    second = ex.value(src, k)
    assert all(a.slope == 0 for a in second)
    delta = sum(a.second * b for a, b in zip(second, ex.NORMAL, strict=True))
    w, _ = ex.solve(matrix, [-second[i].second for i in kept] + [0])
    arc = ex.chart([Cubic(x, a, b / 2) for x, a, b in zip(src, k, w, strict=True)])
    assert all(arc[i].v[2] == 0 for i in kept)
    projection = sum(x * b for x, b in zip(arc, ex.NORMAL, strict=True))
    assert 2 * projection.v[2] == delta
    return delta, det, 6 * det * projection.v[3]


def interpolate(values, bound):
    # Newton interpolation on 0,1,... with a forward-difference cross-check.
    diffs = list(values)
    basis = [Q(1)]
    result = [Q(0)] * (bound + 1)
    for j in range(bound + 1):
        for i, b in enumerate(basis):
            result[i] += diffs[0] * b
        diffs = [b - a for a, b in pairwise(diffs)]
        basis = [
            (a - j * b) / (j + 1)
            for a, b in zip([Q(0)] + basis, basis + [Q(0)], strict=True)
        ]
    assert not any(diffs)
    assert all(
        sum(c * x**i for i, c in enumerate(result)) == y for x, y in enumerate(values)
    )
    return result


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def coprime(a, b, p):
    def reduce(v):
        return trim([x.numerator * pow(x.denominator, -1, p) % p for x in v])

    f, g = reduce(a), reduce(b)
    assert len(f) == len(a)
    while g:
        while len(f) >= len(g):
            scale = f[-1] * pow(g[-1], -1, p) % p
            for j, c in enumerate(reversed(g), 1):
                f[-j] = (f[-j] - scale * c) % p
            trim(f)
        f, g = g, f
    assert len(f) == 1


def check():
    base = ex.check_plane()
    rstep = direction(base)
    data = [
        sample([a + j * b for a, b in zip(base, rstep, strict=True)]) for j in range(32)
    ]
    delta, det, cubic = [
        interpolate(values, bound)
        for values, bound in zip(zip(*data, strict=True), (14, 7, 30), strict=True)
    ]
    assert delta[14]
    prime = 1009
    assert all(prime % i for i in range(2, 32))
    derivative = [a * i for i, a in enumerate(delta) if i]
    for entry in [derivative, det, cubic]:
        coprime(delta, entry, prime)
    print(
        "32 rational evaluations; degrees",
        *[len(trim(v)) - 1 for v in [delta, det, cubic]],
    )
    print("Degree 14 retained modulo", prime, "and all three gcds equal 1")


if __name__ == "__main__":
    check()
