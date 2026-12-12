"""Exact data, volume and strict transition margins for MIXED-FOUR-ELEVENTHS.md."""
from fractions import Fraction as Q
from itertools import product
from verify_o8_bounded_offsets import data, dot, multitied, n2
from verify_o8_near_critical import slope_test


def verify():
    e = Q(4, 11)
    D = data(4)
    u = (-2, 1, 0)
    _, _, roots, persistent = multitied(4)
    assert set(roots[e]+persistent) == {u, (16, -1, -4)}
    assert {(x, y) for x, y in D if dot(x, u) == 0} == {
        ((1, 2, 1), -1), ((1, 2, 3), 1), ((1, 2, 4), 1)}
    active = [(x, y, 8 if x[2] == 4 else 1) for x, y in D if dot(x, u) > 0]
    grad = tuple(sum(w*y*x[k] for x, y, w in active) for k in range(3))
    second = tuple(sum(w*dot(x, u)*x[k] for x, _, w in active) for k in range(3))
    assert grad == (3, 6, 23) and second == (16, 54, 47)
    masks = [0, 1, 3, 4, 6, 7]
    assert sum(a & b == a for a, b in product(masks, repeat=2)) == 17
    table = {}
    for m in masks:
        g = tuple(grad[k]+sum(weight*(1, 2, j)[k]
                              for bit, j, weight in [(1, 1, -1), (2, 3, 1), (4, 4, 8)]
                              if m & bit) for k in range(3))
        assert g[1] == 2*g[0]
        table[m] = (g[0], g[2], *(dot(g, (1, 2, c)) for c in (1, 3, 4)), n2(g))
    assert list(table.values()) == [
        (3, 23, 38, 84, 107, 574), (2, 22, 32, 76, 98, 504),
        (3, 25, 40, 90, 115, 670), (11, 55, 110, 220, 275, 3630),
        (12, 58, 118, 234, 292, 4084), (11, 57, 112, 226, 283, 3854)]
    q = Q(44, 100)
    assert 17*(Q("1.02")*q)**6/(Q("0.99")*q)**2 < Q("0.734")
    assert Q(1, 512*9**2)**2 < Q(1, 10**8)
    assert Q(115, 275) < Q("0.42") < Q("0.439")
    assert Q("0.99")-Q("0.01")*Q("0.43")-Q("0.43")**2-Q(1, 10**8) > Q("0.80")
    assert Q("0.43")*454 < Q("0.8")*252
    assert Q("0.989") > Q(110, 112)
    assert Q("1.01")*110 < 118
    assert Q(32, 38) < Q(22, 23)
    assert 2*Q(98, 107)-1-Q(1, 10**8) > Q("0.82")
    assert 115 < 275*Q("0.439")
    margins = [(55-25*Q("1.01"))*Q("0.82")-1,
               (110-40*Q("1.01"))*Q("0.82")-24,
               (57-25*Q("1.01"))*Q("0.989")-25,
               (283-115*Q("1.01"))*Q("0.989")-115]
    assert min(margins) > 0
    for m in masks:
        f, g = table[m][:2]
        if m in [0, 1, 3]:
            assert 2*f-g == {0: -17, 1: -18, 3: -19}[m]
        if m in [4, 6, 7]:
            assert 3*g < 23*f
    assert 47 < 124
    print("six masks, 17 pairs, two balanced rays. Strict margins:", margins)
    slope_test(e)


if __name__ == "__main__":
    verify()
