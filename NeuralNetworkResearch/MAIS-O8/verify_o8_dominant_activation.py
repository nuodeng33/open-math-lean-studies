"""Finite tests for DOMINANT-ACTIVATION.md. Run python -B with assertions.

The single-row comparisons allow arbitrary nonnegative residuals. The
floating trajectories here do not purport to realize infinite reversals.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random
from math import sqrt


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def data(L):
    return [((1, p, c), 1 if c > p else -1)
            for p in range(L+1) for c in range(1, L+1) if p != c]


def grid():
    count = 0
    for L in range(4, 9):
        xs = data(L)
        for b, r, v in product(range(-6, 7), repeat=3):
            t = v-r
            active = [(b+r*x[1]+v*x[2], y) for x, y in xs]
            Z = max(0, max(a for a, _ in active))
            if any(a > 0 and y > 0 for a, y in active):
                assert t >= -Z or b+t >= -L*Z
            if any(a > 0 and y < 0 for a, y in active):
                assert t <= Z and b+t <= 2*Z
            count += 1
    return count


def intervals():
    rng = Random(810534)
    checks = 0
    for L in (4, 5, 6):
        B = 2*L+1
        xs = data(L)
        for sign in (-1, 1):
            for trial in range(64):
                a = sign*rng.uniform(.1, 5)
                u = [rng.uniform(-1, 1) for _ in range(3)]
                eta = .002
                states, steps = [], []
                for k in range(25):
                    z = [max(0., dot(x, u)) for x, y in xs]
                    states.append((abs(a), max(z)))
                    if k == 24:
                        break
                    raw = [rng.random() for _ in xs]
                    beta = [b/sum(raw) if h > 0 else 0.
                            for b, h in zip(raw, z)]
                    g = sum(y*b*h for b, (_, y), h in zip(beta, xs, z))
                    if sign*(a+eta*g) <= 0:
                        break
                    V = [sum(y*b*x[d] for b, (x, y) in zip(beta, xs))
                         for d in range(3)]
                    rp = sum(b for b, (_, y) in zip(beta, xs) if y == 1)
                    rm = sum(b for b, (_, y) in zip(beta, xs) if y == -1)
                    v = [w+eta*a*d for w, d in zip(u, V)]
                    inc = sign*((v[2]-v[1])-(u[2]-u[1]))
                    wp = eta*abs(a)*rp
                    assert min(inc, inc + sign*(v[0]-u[0])) >= wp-1e-12
                    steps.append((wp, bool(rp), bool(rm)))
                    a, u = a+eta*g, v
                for left in range(len(steps)):
                    right = len(steps)
                    m, z = map(max, zip(*states[left:]))
                    a0, z0 = states[left]
                    a1, z1 = states[right]
                    right_sign = 1 if sign > 0 else 2
                    wrong_sign = 3-right_sign
                    last = max((k for k in range(left, right)
                                if steps[k][wrong_sign]), default=-1)
                    if steps[left][right_sign] and last >= 0:
                        w = sum(b for b, _, _ in steps[left:last+1])
                        assert w <= (L+2)*(z0+z1+B*B*eta*m)+eta*m+1e-10
                        assert z <= z0+z1+B*B*w+1e-10
                        if m > 2*max(a0, a1):
                            if sign > 0:
                                assert m/2 <= eta*z+2*z*w/m+1e-10
                            else:
                                assert m*m <= 4*z*w+1e-10
                    else:
                        assert m <= max(a0, a1)+1e-10
                        assert z <= max(z0, z1)+1e-10
                    checks += 1
    return checks


def bands():
    count = 0
    for F in (7, 50, 10**6):
        delta = Q(1, 10**4)
        jump = Q(1, 1000*F)
        assert jump < Q(1, 2*F)
        assert jump**2*(1+(F+jump)**2) < delta
        assert (F+jump)/F < 2
        assert (Q(1, F)-jump)*F >= Q(1, 2*F)
        assert (F+jump)**2 <= 2*F**2
        for n in range(1, 14):
            for word in product((-1, 1), repeat=n):
                if any(x > y for x, y in zip(word, word[1:])):
                    continue
                starts = [Q(1)]
                for d in word:
                    starts.append(starts[-1]*Q(F)**d)
                assert sum(x*x for x in starts) <= 2*(starts[0]**2+starts[-1]**2)
                count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("grid states", grid())
    print("constant-sign subintervals", intervals())
    print("ordered band strings", bands())
