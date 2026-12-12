"""Finite identities for RESIDUAL-PERSISTENCE.md."""
from fractions import Fraction as Q
from itertools import product
from math import exp
from random import Random

from verify_o8_dyadic_loss import dot, grid, norm2, update


def rolling(x, n):
    return [sum(x[max(0, t-n):t+1], Q(0))/(n+1) for t in range(len(x)+n)]


def peak(x, s, m):
    return max(Q(sum(x[s:s+j]), j) for j in range(1, m+1))


def finite():
    scales = [1, 2, 4, 8]
    m = scales[-1]
    checks = weighted = 0
    for f in product((0, 1, 3), repeat=6):
        maxima = [peak(f, s, m) for s in range(-m, len(f))]
        assert norm2(maxima) <= 8*norm2(f)
        vals = [norm2(rolling(f, n)) for n in scales]
        assert vals[-1] <= 4*min(vals)
        lags = sum(Q(dot(f[:-k], f[k:]), k) for k in range(1, m//2+1))
        assert lags <= 5*sum(vals)
        checks += 1
        # A synthetic gate with exact crossing, zero contact and recrossing.
        u = [2]
        for i, x in enumerate(f[:-1]):
            u.append(u[-1]+(-x if i % 2 == 0 else x))
        z = [1 if x <= 0 and any(v > 0 for v in u[:t]) else 0
             for t, x in enumerate(u)]
        costs = [x+y for x, y in zip(f, z)]
        for s, x in enumerate(u):
            ids = [t for t in range(s+1, len(u)) if (x > 0) != (u[t] > 0)]
            if not ids:
                continue
            d = ids[0]-s
            err = sum(Q(abs(x)*sum(costs[t] for t in ids if t-s <= n), (n+1)**2)
                      for n in scales)
            assert abs(x) <= d*peak(f, s, m)
            assert err <= 2*peak(f, s, m)*peak(costs, s+1, m)
            weighted += 1
    print("maximal and lag tests, first switches", checks, weighted)


def sign_windows():
    tests = 0
    rng = Random(28019)
    for _ in range(150):
        a = [rng.randrange(-9, 10) for _ in range(14)]
        r = [Q(rng.randrange(9), 8) for _ in a]
        coef = [rng.randrange(1, 7) for _ in a]
        f = [abs(x)*y for x, y in zip(a, r)]
        motion = [x*y*c for x, y, c in zip(a, r, coef)]
        q = sum((x-y)**2 for x, y in zip(a, a[1:]))
        for n in (1, 2, 4, 8, 16):
            assert norm2(rolling(f, n)) <= (2*norm2(rolling(motion, n))
                                            + 2*49*(n+1)**2*q)
            tests += 1
    print("padded sign windows", tests)


def logistic():
    rng = Random(90834)
    tests = entries = exits = 0
    for length, width, scale in product((4, 6), (1, 2, 5), (0.1, 1, 10, 80)):
        data = grid(length, False)
        weights = [0.7*(p[2] == length)/length + 0.3/length**2 for p in data]

        def coeff():
            return rng.uniform(-scale, scale)

        state = [coeff() for _ in range(width)], [[coeff() for _ in range(3)]
                                                 for _ in range(width)]
        states = []
        for _ in range(36):
            new, gain, velocity = update(data, weights, state, 1/64)
            states.append((state, gain, velocity))
            state = new
        for t, ((a, u), gain, d) in enumerate(states):
            for lag in range(1, min(t, 8)+1):
                (b, w), prior, _ = states[t-lag]
                da = tuple(x-y for x, y in zip(a, b))
                du = tuple(x-y for r, s in zip(u, w) for x, y in zip(r, s))
                err = (2*length+1)*(norm2(da)*norm2(du))**0.5
                for p, weight in zip(data, weights):
                    y = 1 if p[2] > p[1] else -1
                    gates = [dot(row, p) for row in u]
                    margin = y*dot(a, [max(0, x) for x in gates])
                    e = exp(-abs(margin))
                    beta = weight*(e if margin > 0 else 1)/(1+e)
                    for j, x in enumerate(gates):
                        old = dot(w[j], p)
                        if (x > 0) == (old > 0) or a[j]*y <= 0:
                            continue
                        entries += int(x > 0)
                        exits += int(x <= 0)
                        err += abs(old)*abs(a[j])*beta
                rhs = dot(d, da+du)-err
                assert gain-prior >= rhs-1e-9*(1+abs(gain)+abs(prior)+abs(rhs))
                tests += 1
    assert entries and exits
    print("logistic pairs, correct entries and exits", tests, entries, exits)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    finite()
    sign_windows()
    logistic()
