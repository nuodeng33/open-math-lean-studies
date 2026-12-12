"""Exact gate geometry used in CONVERGENT-PAIR-CURVATURE.md."""
from fractions import Fraction as Q
from itertools import product

from verify_o8_bounded_offsets import data, dot, multitied, n2
from verify_o8_positive_decision import CUTOFF, check


def gradient(strict, ties, weights, mask, orientation=1):
    terms = strict + [pair for pair, on in zip(ties, mask, strict=True) if on]
    return tuple(sum(orientation * weights[x] * y * x[j] for x, y in terms)
                 for j in range(3))


def test_double(strict, ties, weights, orientation=1):
    """P has positive oriented label, Z negative."""
    pairs = sorted(ties, key=lambda xy: -orientation * xy[1])
    (P, yp), (Z, yz) = pairs
    assert orientation * yp == 1 and orientation * yz == -1
    g = gradient(strict, pairs, weights, (0, 0), orientation)
    pp, pz, zz = n2(P), dot(P, Z), n2(Z)
    det = pp * zz - pz**2
    assert det > 0
    a = Q(dot(g, P)*zz - dot(g, Z)*pz, det)
    b = Q(dot(g, P)*pz - dot(g, Z)*pp, det)
    assert a > 0 and b > 0 and all(g[i] == a*P[i]-b*Z[i] for i in range(3))
    for p, z in product(range(2), repeat=2):
        h = gradient(strict, pairs, weights, (p, z), orientation)
        assert dot(h, P) > 0
        assert dot(h, Z) > 0 or (orientation == -1 and
                                 (p, z) == (0, 1) and dot(h, Z) == 0)


def vertical(L, strict, ties, weights):
    p = L-2
    assert [x for x, y in ties] == [(1, p, j) for j in range(1, L+1) if j != p]
    n = len(ties)
    masks = [(1,)*i + (0,)*(n-i) for i in range(n)]
    masks += [(0,)*i + (1,)*(n-i) for i in range(n)]
    low = [m for m in masks if not m[-1]]
    high = [m for m in masks if m[-1]]
    assert len(low) <= 5
    x1, xL = ties[0][0], ties[-1][0]
    h = {m: gradient(strict, ties, weights, m) for m in masks}
    J = lambda v: dot(v, x1)-(L-1)*v[2]
    assert J(h[(0,)*n]) < 0
    for x, y in ties:
        assert y*J(x) < 0
        lo = [dot(h[m], x) for m in low]
        hi = [dot(h[m], x) for m in high]
        assert 0 < min(lo) and max(lo) < min(hi)
    lo = [dot(h[m], xL) for m in low]
    hi = [dot(h[m], xL) for m in high]
    assert max(lo) < Q(43, 100)*min(hi)
    assert min(hi) > Q(45, 100)*max(hi)
    assert 5*Q(45, 100)**4 < 1
    assert 5*Q(44, 100)**3 < 1
    return max(lo), min(hi), max(hi)


def verify(L):
    check(L)
    D = data(L)
    _, _, roots, persistent = multitied(L)
    stats = [0, 0, 0]
    for eps, rays in roots.items():
        if eps >= CUTOFF[L]:
            continue
        weights = {x: 1 + L*(1-eps)*(x[2] == L)/eps for x, _ in D}
        for u in rays:
            strict = [(x,y) for x,y in D if dot(u,x) > 0]
            ties = [(x,y) for x,y in D if dot(u,x) == 0]
            if all(y > 0 for _,y in ties):
                stats[0] += 1
            elif len(ties) == 2:
                test_double(strict, ties, weights)
                stats[1] += 1
            else:
                assert u == (2-L,1,0)
                print('vertical', L, eps, vertical(L, strict, ties, weights))
                stats[2] += 1
    for u in persistent:
        strict = [(x,y) for x,y in D if dot(u,x) > 0]
        ties = [(x,y) for x,y in D if dot(u,x) == 0]
        weights = {x: Q(1) for x, _ in D}
        if L == 4:
            assert u == (16,-1,-4)
            P, Z = (1,0,4), (1,4,3)
            g = gradient(strict, ties, weights, (0,0))
            assert (dot(P,g), dot(Z,g), n2(P), dot(P,Z), n2(Z)) == (29,-26,17,13,26)
            assert 4/CUTOFF[L] - 3 > 4
        else:
            assert all(x[2] < L for x,_ in strict+ties)
            test_double(strict, ties, weights, -1)
    assert stats == {4:[8,0,1], 5:[15,3,1], 6:[32,11,1]}[L], stats
    print('isolated rays (positive, mixed double, vertical)', stats)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions required")
    for L in CUTOFF:
        verify(L)
