"""Exact projection, barrier and paired-ratio checks for L11-PERSISTENT-TOP.md.

All unbounded parameter inequalities are checked at the level of
constant or affine factors. The last tests evaluate the two-step
identities on rational data, without simulating logistic training.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product

from verify_o8_tied_mask_potential import dot, grid, label, mul, sub, total

stats = Counter()
ray = (88, -5, -8)
active = [x for x in grid(11) if dot(x, ray) > 0]
ties = [x for x in grid(11) if dot(x, ray) == 0]
X, Y = (1, 0, 11), (1, 8, 6)
h = total(*(mul(label(x), x) for x in active))
threshold = Q(884, 67)
bits = (0, 1)


def mask(alpha, e, a):
    return total(h, mul(alpha*e, X), mul(-a, Y))


def check_grid():
    assert len(active) == 78 and len(set(grid(11))) == 121
    assert all(x[2] < 11 for x in active)
    assert set(ties) == {X, Y} and (label(X), label(Y)) == (1, -1)
    assert h == (0, -208, 130) and dot(h, ray) == 0
    assert (dot(h, h), dot(h, X), dot(h, Y)) == (60164, 1430, -884)
    assert (dot(X, X), dot(X, Y), dot(Y, Y)) == (122, 67, 101)
    for e, a in product(bits, repeat=2):
        # Compare affine coefficients using endpoint and first difference.
        z = mask(0, e, a)
        delta = sub(mask(1, e, a), z)
        assert (dot(X, z), dot(X, delta)) == (1430-67*a, 122*e)
        assert (dot(Y, z), dot(Y, delta)) == (-884-101*a, 67*e)
        assert dot(X, z) >= 1363 and dot(X, delta) >= 0
        assert dot(Y, z) < 0 and dot(Y, mask(threshold, e, a)) <= 0
        assert dot(h, mul(-a, Y)) >= 0 and dot(h, delta) >= 0
        stats["masks"] += 1


def check_barrier():
    lam = Q(dot(h, h), dot(h, X))
    ell = sub(h, mul(lam, X))
    d = -dot(ell, Y)/985
    assert 42 < lam < 43 and 0 < d < 4
    for a in bits:
        normal = total(ell, mul(a*d, Y))
        assert max(normal) < 0 and dot(normal, X) < 0
        assert dot(normal, sub(h, mul(a, Y))) == 0
        for x in active:
            assert dot(normal, x) < 0
            stats["strict projections"] += 1
        for z, z_new in product(range(-4, 5), repeat=2):
            if (z > 0) != a:
                continue
            assert d*(max(z_new, 0)-max(z, 0)) >= a*d*(z_new-z)
            stats["hinge bounds"] += 1
        assert dot(Y, mask(0, 0, a)) <= -884
        assert dot(Y, mask(threshold, 1, 0)) == 0
    # An increase of the Y status at X off cannot increase the X projection.
    for a, b in product(bits, repeat=2):
        if b >= a:
            assert dot(X, mask(0, 0, b)) <= dot(X, mask(0, 0, a))


def affine_nonnegative(value, slope):
    """Certify f(alpha) = value+slope*(alpha-threshold) on the hard range."""
    assert value >= 0 and slope >= 0
    stats["affine bounds"] += 1


def check_constants():
    j = 1430+122*threshold
    assert j > 3000 and j-67 > 1500
    for a, b in product(bits, repeat=2):
        if b <= a:
            # Cross-multiplied upper bound in the off-to-on case.
            affine_nonnegative(1430*(j-67*b)-(1430-67*a)*j, 67*a*122)
    affine_nonnegative(1650*j-1500*(2*(67*threshold-884)+101),
                       1650*122-1500*134)
    assert Q(1500*134, 122) < 1650 < Q(7, 10)*30082
    kmax = Q(1, 100)
    assert 1-kmax-kmax-kmax/2-kmax > Q(9, 10)
    assert 1-kmax-kmax-kmax/2-Q(1, 4) > Q(7, 10)
    assert Q(2, 1)/Q(9, 10) < 3 and Q(3, 64) < Q(1, 2)


def check_ratio():
    for alpha in (threshold, Q(985, 67), Q(16), Q(237, 8), Q(10**7)):
        eps = 11/(alpha+10)
        s = eps/242
        assert (11-10*eps)/eps == alpha and 0 < eps <= 1
        j = 1430+122*alpha
        r0 = 1500/j
        gamma = 70/j
        assert r0 < Q(1, 2) and r0-gamma == 1430/j
        v = [mask(alpha, 1, a) for a in bits]
        products = {dot(x, y) for x, y in product(v, repeat=2)}
        assert max(products)-min(products) <= 2*abs(67*alpha-884)+101
        assert r0*(max(products)-min(products)) < 1650
        k0 = min(Q(1, 100), gamma/64)
        scale = min(k0/max(products), k0/30082)/2
        # scale stands for eta^2 s^2. Test endpoints and intermediate values.
        for p, n, kappa, r in product(products, products,
                                      (scale*30082, k0), (r0, r0/2, r0-gamma)):
            q = 1-kappa
            dp, dn = scale*p, scale*n
            D = q+dp-kappa*r
            rnew = ((q+dn)*r-kappa*D)/D
            assert D > Q(9, 10)
            assert D*(rnew-r) == r*(dn-dp)-kappa*(q+dp-kappa*r-r*r)
            assert rnew < r
            stats["paired ratio checks"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check_grid()
    check_barrier()
    check_constants()
    check_ratio()
    print(dict(stats))
