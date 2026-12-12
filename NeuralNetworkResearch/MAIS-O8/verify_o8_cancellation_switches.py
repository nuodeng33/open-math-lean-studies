"""Finite checks for CANCELLATION-AND-SWITCHES.md.

Use python -B verify_o8_cancellation_switches.py with assertions. The
geometric tests are exact. The logistic replay checks finite inequalities
at convenient steps, without using or certifying a convergence threshold.
"""
from fractions import Fraction as Q
from itertools import product
from math import sqrt
from random import Random
from verify_o8_residual_clock import simulate, shifted, dot, norm2


def grid(L):
    return [((p, c), 1 if p < c else -1)
            for p in range(L+1) for c in range(1, L+1) if p != c]


def geometry():
    count = slopes = degenerate = 0
    smallest = Q(1000)
    for L in range(4, 17):
        classes = {s: [x for x, y in grid(L) if y == s] for s in (1, -1)}
        for top in (True, False):
            pair = {1: (L-1, L), -1: (L, L-1)} if top else {1: (0, 1), -1: (2, 1)}
            for r, v in product(range(-4, 5), repeat=2):
                if (r+v >= 0) != top:
                    continue
                slope = (r, v)
                best = {s: max(dot(slope, x) for x in cls) for s, cls in classes.items()}
                for s in (1, -1):
                    P, N = pair[s], pair[-s]
                    # Each nearest endpoint is active whenever both classes are.
                    assert dot(slope, P) >= min(best.values())
                    if dot(slope, P) > dot(slope, N):
                        assert dot(slope, N) == best[-s]
                    slopes += 1
            for s in (1, -1):
                P, N = pair[s], pair[-s]
                for k, x in product(classes[-s], classes[s]):
                    if k == N or x == P:
                        continue
                    u, w = (2*L-1-sum(y) if top else y[1]-1 for y in (k, x))
                    d, e = (abs(y[0]-y[1]) for y in (k, x))
                    den = w*(1+d)+u*(1+e)
                    assert den > 0
                    a, b = den-2*w, den-2*u
                    assert 0 < a <= den and 0 <= b <= den and a+b >= den
                    assert all(a*P[j]+(den-a)*k[j] == b*N[j]+(den-b)*x[j]
                               for j in range(2))
                    if a < den:
                        assert a+b > den-a
                        smallest = min(smallest, Q(a+b, den-a))
                    else:
                        degenerate += 1
                    count += 1
    return count, degenerate, smallest, slopes


def logistic():
    rng = Random(29951)
    steps = switches = only_wrong = windows = 0
    for L, eps, scale in product((4, 5, 6), (1., .2), (.1, 1., 4.)):
        B = 2*L+1
        rows = [((1, p, c), y, eps/L**2+(1-eps)*(c == L)/L)
                for (p, c), y in grid(L)]
        eta = .005
        for _ in range(9):
            u = tuple(tuple(rng.gauss(0, scale) for _ in range(3)) for _ in range(2))
            a = tuple(rng.gauss(0, 1.) for _ in range(2))
            states, _, _ = simulate(rows, scale, eta, a, u)
            for i, (s, end) in enumerate(zip(states, states[1:])):
                for j in range(2):
                    active = [n for n, z in enumerate(s.z) if z[j] > 0]
                    R = sum(s.beta[n] for n in active)
                    A = s.a[j]
                    W = cost = 0.
                    changed = 0
                    for (_, y, _), z, z1, beta in zip(rows, s.z, end.z, s.beta):
                        W += y*beta*A*(z1[j]-z[j])
                        if (z[j] > 0) != (z1[j] > 0):
                            changed += 1
                            if A*y < 0:
                                cost += beta
                    assert W/eta >= A*A*(R*R/2-B*B*R*cost)-1e-8
                    switches += changed
                    if active and all(rows[n][1]*A < 0 for n in active):
                        assert W >= -1e-10
                        assert all(z1[j] <= z[j]+1e-10 for z, z1 in zip(s.z, end.z))
                        only_wrong += int(changed > 0)
                    steps += 1
                for f in states[:i]:
                    lhs = right = 0.
                    for (_, y, _), z, z0, b, b0 in zip(rows, s.z, f.z, s.beta, f.beta):
                        single = (b0-b)*y*(dot(z, s.a)-dot(z0, f.a))
                        lhs += single
                        # Relative logistic comparison in (7).
                        assert (b0-b)**2 <= max(b0, b)*single+1e-12
                    da = sqrt(norm2(shifted(s.a, f.a, -1)))
                    du = sqrt(sum(norm2(shifted(x, y, -1)) for x, y in zip(s.u, f.u)))
                    right = da*(sqrt(norm2(s.g))+sqrt(norm2(f.g)))
                    right += B*du*(sqrt(norm2(s.a))+sqrt(norm2(f.a)))
                    assert lhs <= right+1e-8
                    windows += 1
    assert switches and only_wrong
    return steps, switches, only_wrong, windows


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("crossings, endpoint intersections, least finite coefficient, slope checks",
          geometry())
    print("row steps, switches, only-wrong switching steps, residual pairs", logistic())
