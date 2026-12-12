"""MIXED-SWITCH-RADIAL.md: rational checks of the retained-work argument."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from random import Random
from verify_o8_mixed_switch_intervals import grid, determinant

rng = Random(85061)
counts = Counter()


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def mul(a, t):
    return tuple(x*t for x in a)


def sign(x):
    return 1 if x[2] > x[1] else -1


def affine_checks():
    for L in (4, 5, 6, 7):
        for tri in combinations(grid(L), 3):
            if determinant(*tri):
                continue
            for k, z, w in permutations(tri):
                if sign(k) == sign(z) or sign(w) != sign(z):
                    continue
                coord = 1 if k[1] != z[1] else 2
                t = Q(w[coord]-k[coord], z[coord]-k[coord])
                assert 0 < t <= L
                assert w == add(mul(k, 1-t), mul(z, t))
                counts["oriented collinear triples"] += 1


def prefixes():
    for L, s in product((4, 6), (-1, 1)):
        xs = grid(L)
        sep = (0, s, -s)
        for _ in range(35):
            base = tuple(Q(rng.randrange(-50, 60), 7) for j in range(3))
            u = base
            retained = errors = (0, 0, 0)
            positive = negative = mass = work = absolute = squares = cross = Q(0)
            for _ in range(9):
                p = (0, 0, 0)
                for x in rng.sample(xs, 5):
                    if dot(x, u) <= 0:
                        continue
                    b = Q(rng.randint(1, 8), 128)
                    e = -s*sign(x)
                    p = add(p, mul(x, b*e))
                    mass += b
                    coeff = e*dot(x, base)
                    positive += b*max(0, coeff)
                    negative += b*max(0, -coeff)
                    absolute += b*dot(x, u)
                work += dot(u, p)
                cross += dot(errors, p)
                squares += dot(p, p)
                retained = add(retained, p)
                error = tuple(Q(rng.randint(-2, 2), 128) for j in range(3))
                errors = add(errors, error)
                u = add(u, add(p, error))
                assert dot(sep, retained) >= mass
                assert dot(retained, retained)*2 >= mass*mass
                assert work == positive-negative+(
                    dot(retained, retained)-squares)/2+cross
                assert absolute >= abs(work)
                counts["paired work identities"] += 1
                counts["negative signed prefixes"] += work < 0


def boundaries():
    # Units of gamma*v_b for W, and v_b for the moving readout v.
    for vb1, wb in product((Q(1), Q(6, 5), Q(4, 3), Q(20)), (Q(1), Q(5, 4), Q(4, 3), Q(2))):
        if wb > Q(101, 100)*vb1:
            continue
        if wb > Q(5, 4):
            assert wb*wb <= 40*(vb1-1)**2
            counts["jump entries"] += 1
        else:
            for vr in (Q(3, 4), Q(1), Q(5, 4)):
                assert 2*vr-wb >= Q(1, 4)
                counts["small entries"] += 1
    for H, coeff, eps, loss in product(
            (1, 2, 10000), (Q(1, 7), Q(23)), (Q(1, 1000), Q(1, 100)), (0, Q(1, 10))):
        gamma = eps/H**2
        # Substitute the signed D estimate into the final radius bound.
        # At equality, M=1 and X=A_n^2-1. Constants here have sample values.
        factor = 1+5*gamma*coeff*H**2
        X = -5*(loss+gamma*(9*H**2*loss+9*gamma))/factor
        assert X >= -45*gamma**2-50*loss
        counts["signed substitutions"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    affine_checks()
    prefixes()
    boundaries()
    assert all(counts.values())
    print(dict(counts))
