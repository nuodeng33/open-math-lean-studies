"""Finite arithmetic for MACROSCOPIC-WRONG-GATE, without orbit claims."""
from fractions import Fraction as Q
from itertools import product
from random import Random

from verify_o8_correct_only_large_row import dot, norm2, add, scale, data, label


def shallow():
    grid = data(5)
    rng = Random(92634)
    count = wrong = behind = 0
    eta = Q(1, 2048)
    for s, direction in [(1, (2, -1, 0)), (-1, (1, 1, -1))]:
        for sign in (-1, 1):
            for trial in range(18):
                shifts = Q(sign, 4096)
                u0 = add(scale(200, direction), (shifts, 0, 0))
                u, a = u0, Q(1)
                V = E = neg = sq = readout = Q(0)
                for i in range(12):
                    # Deterministic denominators keep these identities exact.
                    weights = [Q(rng.randint(1, 63), 2048) for _ in grid]
                    du, da = (0, 0, 0), 0
                    for x, b in zip(grid, weights, strict=True):
                        z = dot(x, u)
                        if z <= 0:
                            continue
                        y = s*label(x)
                        if y < 0:
                            wrong += 1
                            assert z <= abs(shifts)+121*V
                        q = eta*a*b
                        old = y*dot(x, u0)
                        if old >= 0:
                            E += q*old
                        else:
                            neg -= q*old
                            behind += 1
                        du = add(du, scale(q*y, x))
                        da += eta*b*y*z
                        V += q
                    u, a = add(u, du), a+da
                    sq += norm2(du)
                    readout += da**2
                    X = norm2(add(u, scale(-1, u0)))
                    assert a*a == 1+2*(E-neg)+X+readout-sq
                    assert a*a >= Q(1, 2)+V*V/4+E+readout/2
                    count += 1
    assert wrong and behind
    return count, wrong, behind


def dying():
    total = crossings = 0
    for n in range(1, 7):
        for w in product((Q(1, 8), Q(1, 4), Q(3, 8)), repeat=n):
            # Nonincreasing wrong gates may turn off with a final overshoot.
            for last in (Q(1, 8), Q(1, 2), Q(1)):
                z = sum(w[:-1])+last*w[-1]
                right = 0
                for i, wk in enumerate(w):
                    assert z > 0
                    assert sum(w[i+1:]) <= z+max(w)
                    right += wk*z
                    z -= wk
                assert z <= 0
                crossings += int(z < 0)
                assert sum(w)**2 <= 2*right+3*max(w)*sum(w)
                total += 1
    return total, crossings


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("prefixes, wrong activations, negative initial terms", shallow())
    print("wrong-only columns and strict overshoots", dying())
