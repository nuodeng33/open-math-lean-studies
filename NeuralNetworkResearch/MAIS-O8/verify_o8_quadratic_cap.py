"""Finite planar products and actual readout comparisons for QUADRATIC-CAP-DRIFT."""
from collections import Counter
from math import cos, sin, hypot
from random import Random

from verify_o8_adaptive_cap import soft
from verify_o8_residual_clock import dot, norm2, shifted, residual_factor

rng = Random(628558)


def rotated(angle, high, low):
    a, b = cos(angle), sin(angle)
    return high*a*a+low*b*b, a*b*(high-low), high*b*b+low*a*a


def mul(c, x):
    a, b, d = c
    return (a*x[0]+b*x[1], b*x[0]+d*x[1])


def op(c):
    a, b, d = c
    return (abs(a+d)+hypot(a-d, 2*b))/2


def diff(a, b):
    return shifted(a, b, -1)


def norm(x):
    return hypot(*x)


def products():
    steps = cases = 0
    for ratio in (0., 1e-15, 1e-9, 1e-4, .12, .24, .25, .51, 1.):
        for _ in range(20):
            angle = rng.uniform(-4., 4.)
            high = 10**rng.uniform(-4, 5)
            base = rotated(angle, high, high*ratio)
            dt = rng.uniform(.05, .49)/high
            last, variation = base, 0.
            x = (0., 0.)
            z = init = (rng.uniform(-1, 1), rng.uniform(-1, 1))
            travel = impulse = free = 0.
            for k in range(250):
                w = k/250
                c = rotated(angle+.008*sin(w*2), high*(1-w*.004), high*ratio*(1-w*.001))
                variation += op(diff(c, last))
                last = c
                source = (0., 0.) if rng.randrange(6) else (rng.uniform(-1, 1), rng.uniform(-1, 1))
                xp = shifted(shifted(x, mul(c, x), -dt), source, 1)
                zp = shifted(z, mul(c, z), -dt)
                free += norm(diff(zp, z))
                travel += norm(diff(xp, x))
                impulse += norm(source)
                assert norm(xp) <= impulse+1e-11
                assert norm(zp) <= norm(z)+1e-11
                x, z = xp, zp
                steps += 1
            assert variation <= op(base)/32
            assert free <= 16*norm(init)+1e-10 and travel <= 17*impulse+1e-10
            cases += 1
    print("planar products, steps", cases, steps)


def actual():
    stats = Counter()
    for _ in range(160):
        L = rng.choice((4, 5, 6))
        rows = [((1, p, c), 1 if c > p else -1, 1/L**2)
                for p in range(L+1) for c in range(1, L+1) if p != c]

        def heights(u):
            return [tuple(max(0., dot(x, v)) for v in u) for x, y, w in rows]

        def evaluate(a, z):
            m = [y*dot(a, v) for v, (x, y, w) in zip(z, rows)]
            mass = [w*residual_factor(h) for h, (_, _, w) in zip(m, rows)]
            value = -sum(w*soft(-h) for h, (_, _, w) in zip(m, rows))
            g = tuple(sum(q*y*v[j] for q, v, (_, y, _) in zip(mass, z, rows)) for j in (0, 1))
            return m, mass, value, g

        a = p = tuple(rng.uniform(-1.2, 1.2) for j in (0, 1))
        u = tuple(tuple(rng.uniform(-.7, .7) for j in range(3)) for i in range(2))
        z0 = heights(u)
        if rng.randrange(4) == 0:
            u = (u[0], u[0])
            z0 = heights(u)
        stats["rank deficient"] += all(v[0] == v[1] for v in z0)
        step = .00004
        T = 60
        start = evaluate(a, z0)[2]
        free = err = dev = summed = motion = 0.
        for k in range(T):
            z = heights(u)
            stats["mask deviation"] += any(bool(x) != bool(y) for r, s in zip(z, z0)
                                            for x, y in zip(r, s))
            _, mass, _, g = evaluate(a, z)
            ma, ba, _, fr = evaluate(a, z0)
            mp, bp, _, gp = evaluate(p, z0)
            # Integrate each Hessian coefficient by its divided difference.
            coeffs = []
            for i in range(len(rows)):
                h = ma[i]-mp[i]
                q = (bp[i]-ba[i])/h if abs(h) > 1e-9 else ba[i]*(1-ba[i]/rows[i][2])
                coeffs.append(q)
            cv = tuple(sum(q*v[j]*v[l] for q, v in zip(coeffs, z0))
                       for j, l in ((0, 0), (0, 1), (1, 1)))
            if k:
                motion += op(diff(cv, previous))
            else:
                initial = cv
            previous = cv
            assert norm(shifted(diff(fr, gp), mul(cv, diff(a, p)), 1)) < 1e-10
            err += norm(diff(g, fr))
            dev += norm(diff(g, gp))
            free += norm2(gp)
            summed += norm(g)
            uu = []
            for j in (0, 1):
                h = tuple(sum(q*y*x[d] for q, (x, y, _), v in zip(mass, rows, z)
                              if v[j] > 0) for d in range(3))
                uu.append(shifted(u[j], h, step*a[j]))
            u, a, p = tuple(uu), shifted(a, g, step), shifted(p, gp, step)
            stats["matrix checks"] += 1
        assert norm(diff(a, p)) <= step*err+1e-11
        if motion <= op(initial)/32:
            assert dev <= 17*err+1e-8
            stats["low variation"] += 1
        assert summed <= (T*free)**.5+dev+1e-10
        v = evaluate(p, z0)[2]
        _, _, q, grad = evaluate(a, z0)
        assert v-start >= .5*step*free-1e-11
        assert q-v >= dot(grad, diff(a, p))-1e-11
        stats["objective tests"] += 1
    assert all(stats.values())
    print("actual intervals", dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    products()
    actual()
