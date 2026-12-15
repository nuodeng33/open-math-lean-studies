"""Signed-sum formula checks. These toy root lists are not circuit inverses."""

from itertools import combinations, product
from math import comb, prod

from sympy.polys.domains import ZZ_I as G

I = G(0, 1)
if not __debug__:
    raise RuntimeError("Keep assertions enabled")


def multiply(moments, x, y):
    return sum(
        (c * a * b for c, a, b in zip(moments, x, reversed(y), strict=True)), G.zero
    )


def sums(v, w):
    return [
        multiply([comb(k, j) for j in range(k + 1)], v[: k + 1], w[: k + 1])
        for k in range(len(v))
    ]


def moments(a, b, c, h):
    base = [G.one] + [G.zero] * h

    def exponential(x):
        return [x**k for k in range(h + 1)]

    for x in a + c:
        e = exponential(I * x)
        base = sums(base, [2 * t if j % 2 == 0 else G.zero for j, t in enumerate(e)])
    states = {0: base}
    for x in b:
        nxt = {}
        for d in [0, 1]:
            e = exponential(I * x * (2 * d - 1))
            for k, value in states.items():
                v = sums(value, e)
                if k + d in nxt:
                    v = [s + t for s, t in zip(nxt[k + d], v, strict=True)]
                nxt[k + d] = v
        states = nxt
    return states[len(b) // 2]


def example(real):
    a = [G(1, 7), G(1, -7)] if real != "A" else [G(1), G(7)]
    b = [G(49, 343), G(49, -343), G(2401, 16807), G(2401, -16807)]
    if real == "B":
        b[:2] = [G(49), G(343)]
    c = [I * 117649] if real != "C" else [G(117649)]
    roots = []
    for s in product([-1, 1], repeat=len(a + c)):
        z = sum((x * y for x, y in zip(a + c, s, strict=True)), G.zero)
        for positive in combinations(range(4), 2):
            roots.append(
                I
                * (
                    z
                    + sum(
                        (x * (1 if j in positive else -1) for j, x in enumerate(b)),
                        G.zero,
                    )
                )
            )
    assert len(roots) == len(set(roots)) == 48
    assert set(roots) == {-x for x in roots}
    assert {G(x.x, -x.y) for x in roots} == set(roots)
    assert all(roots)
    actual = [int(x.x) for x in roots if not x.y]
    assert len(actual) == (0 if real else 16)
    n = len(roots)
    ms = moments(a, b, c, n)
    assert ms == [sum((x**k for x in roots), G.zero) for k in range(n + 1)]
    coeff = [1]
    for k in range(1, n + 1):
        v = sum((coeff[k - j] * ms[j] for j in range(1, k + 1)), G.zero)
        assert not v.y and int(v.x) % k == 0
        coeff.append(-int(v.x) // k)
    assert not any(coeff[1::2])
    for t in [0, 1, 10**7, *([max(actual) - 1] if actual else [])]:
        val = sum(v * t ** (n - j) for j, v in enumerate(coeff))
        assert prod((t - x for x in roots), start=G.one) == G(val)
        if actual and t == max(actual) - 1:
            assert val < 0
        else:
            assert val > 0
    print(real or "none", len(actual), "real signed sums out of 48")


def differences():
    for u, v, w in [(3, 5, 7), (-4, 1, 1), (1, -11, 7)]:
        assert (
            sum(s * t * (u + s * v + t * w) ** 2 for s, t in product([-1, 1], repeat=2))
            == 8 * v * w
        )
    e = {(4 * j) % 29 for j in range(29)}
    assert len(e) == 29
    assert len({min(j, -j % 29) for j in e if j}) == 14


if __name__ == "__main__":
    differences()
    for s in ("", "A", "B", "C"):
        example(s)
