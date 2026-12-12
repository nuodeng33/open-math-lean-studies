"""Exact tests of the positive multiple-tie argument for the eight length-four rays."""
from fractions import Fraction as Q
from itertools import combinations, product

from verify_o8_bounded_offsets import cross, data, dot, mul, multitied, n2
from verify_o8_effective_step import certificate
from verify_o8_near_critical import endpoint_data, slope_test


def minus(x, y):
    return tuple(a-b for a, b in zip(x, y))


def test_ray(L, u, eps, *, common_step_power=None):
    D = data(L)
    ties = [(x, y) for x, y in D if dot(x, u) == 0]
    assert len(ties) >= 2 and all(y == 1 for x, y in ties)
    X = [x for x, y in ties]
    J = [(x, y) for x, y in D if dot(x, u) > 0]
    w = lambda x: eps/(2*L*L) + (1-eps)*int(x[2] == L)/(2*L)
    h0 = tuple(sum(w(x)*y*x[k] for x, y in J) for k in range(3))
    assert dot(h0, u) == 0 and n2(h0) > 0
    masks = [tuple(h0[k]+sum(b*w(x)*x[k] for b, x in zip(bits, X)) for k in range(3))
             for bits in product((0, 1), repeat=len(X))]
    orient = 1 if dot(cross(u, h0), X[0]) > 0 else -1
    v = mul(orient, cross(u, h0))
    for h in masks:
        assert dot(h0, h) > 0 and dot(u, h) == 0 and dot(v, h) >= 0
        for x in X:
            assert dot(h0, x) > 0 and dot(v, x) > 0 and dot(x, h) > 0
            assert orient*dot(u, cross(h, x)) > 0
            assert dot(v, h)*dot(h0, x) < dot(v, x)*dot(h0, h)
    full = masks[-1]
    delta = min(1-dot(h, x)/dot(full, x) for h in masks[:-1] for x in X)
    b_sq = min(n2(minus(h, g)) for h, g in combinations(masks, 2) if h != g)
    assert min(delta, b_sq) > 0
    B = 2*L+1
    power = certificate(L, eps) if common_step_power is None else common_step_power
    eta = Q(1, 1 << power)
    assert 4*eta*B < delta/4 and 16*(eta*B)**2*n2(full) < b_sq
    # Additional uniform-step check on the length-four data.
    if L == 4:
        cap = Q(1, 512*B**3)
        assert 4*cap*B < delta/4 and 16*(cap*B)**2*n2(full) < b_sq
    print(eps, "ray", u, "masks", len(masks), "slope loss", delta, "exponent", power)
    return len(X)*len(masks)


if __name__ == "__main__":
    endpoint_data()
    _, _, roots, persistent = multitied(4)
    assert persistent == [(16, -1, -4)]
    parameters = sorted(e for e in roots if e < Q(28, 55) and e != Q(4, 11))
    assert len(parameters) == 8
    count = 0
    for e in parameters:
        slope_test(e)
        for u in roots[e]:
            count += test_ray(4, u, e)
    print("positive ray mask/input pairs", count)
