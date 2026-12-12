"""Finite checks for GROUPED-DISPLACEMENT.md, not convergence tests."""
from itertools import product
from random import Random
from verify_o8_residual_clock import dot, norm2, shifted, simulate


def runs(flags):
    k = 0
    while k < len(flags):
        if not flags[k]:
            k += 1
            continue
        a = k
        while k < len(flags) and flags[k]:
            k += 1
        yield a, k


def interval_tests():
    ends = intersections = ignored = 0
    for n in range(1, 10):
        for a in range(n):
            for b in range(a+1, n+1):
                for s in range(n):
                    for t in range(s+1, n+1):
                        if max(a, s) >= min(b, t) or a <= s <= t <= b:
                            continue
                        assert s <= a < t or s <= b-1 < t
                        ends += 1
                # One deleted block, arbitrary cut into runs above
                # the hinge threshold. Treat all other steps as retained.
                for flags in product((0, 1), repeat=n):
                    kept = 0
                    for s, t in runs(flags):
                        if max(a, s) >= min(b, t):
                            continue
                        if a <= s and t <= b:
                            ignored += 1
                        else:
                            kept += 1
                    assert kept <= 2
                    intersections += 1
    return ends, intersections, ignored


def rational():
    # Subadditivity over intersections with successive blocks and
    # the diameter bound on radial loss with an exact upper norm.
    rng = Random(810777)
    checks = 0
    for _ in range(80):
        n = 20
        points = [(rng.randrange(40, 46), rng.randrange(-4, 5))
                  for _ in range(n+1)]
        flags = [rng.randint(0, 1) for _ in range(n)]
        # Split some adjacent blocks even without a retained step.
        parts = []
        for s, t in runs(flags):
            while s < t:
                e = rng.randint(s+1, t)
                parts.append((s, e))
                s = e

        def diameter2(a, b):
            return max(norm2(shifted(x, y, -1))
                       for x in points[a:b+1] for y in points[a:b+1])
        diam = [diameter2(a, b) for a, b in parts]
        for s in range(n):
            for t in range(s+1, n+1):
                count = 0
                paid = 0
                loss = 0
                work = 0
                d = (2, -3)
                for (a, b), cap in zip(parts, diam):
                    l, h = max(s, a), min(t, b)
                    if l >= h:
                        continue
                    assert diameter2(l, h) <= cap
                    count += 1
                    paid += cap
                    loss += norm2(points[l])-norm2(points[h])
                    step_work = sum(dot(d, shifted(points[k+1], points[k], -1))
                                    for k in range(l, h))
                    assert step_work == dot(d, shifted(points[h], points[l], -1))
                    work += step_work
                assert loss**2 <= count*paid*(2*46)**2
                assert work**2 <= count*paid*norm2(d)
                checks += 1
    return checks


def paths():
    """Check the running clock bound and the ordinary hinge telescope."""
    rng = Random(71201)
    clock = hinge = 0
    for L, eps, scale in product((4, 5, 6), (1., .2), (1., 5.)):
        B = 2*L+1
        rows = [((1, p, c), 1 if p<c else -1, eps/L**2+(1-eps)*(c==L)/L)
                for p in range(L+1) for c in range(1, L+1) if p != c]
        eta = .002
        for _ in range(10):
            u = tuple(tuple(rng.gauss(0, scale) for _ in range(3)) for _ in range(2))
            a = tuple(rng.choice((-1, 1))*rng.uniform(.5, 2.) for _ in range(2))
            states, _, _ = simulate(rows, scale, eta, a, u)
            M = max(norm2(t.a)**.5 for t in states)
            c = min(norm2(t.a)**.5 for t in states)/M
            for s, t in zip(states, states[1:]):
                j = int(abs(s.a[1]) > abs(s.a[0]))
                l = 1-j
                Rj = sum(b for z, b in zip(s.z, s.beta) if z[j] > 0)
                Rl = sum(b for z, b in zip(s.z, s.beta) if z[l] > 0)
                exclusive = sum(b for z, b in zip(s.z, s.beta)
                                if z[l] > 0 and z[j] == 0)
                p = Rj+abs(s.a[l])*exclusive/M
                A = norm2(s.a)**.5
                charge = A*A*Rj+A*abs(s.a[l])*Rl
                assert c*c*M*M*p <= charge+1e-9
                du2 = sum(norm2(shifted(x, y, -1)) for x, y in zip(s.u, t.u))
                assert du2 <= 2*B*B*eta**2*M*M*p+1e-9
                clock += 1
            for s in range(len(states)-1):
                for t in range(s+1, len(states)):
                    q = sum(norm2(shifted(states[i+1].a, states[i].a, -1))
                            for i in range(s, t))
                    total = eta*scale**2*sum(f.hinge for f in states[s:t])
                    left = norm2(states[t].a)-norm2(states[s].a)
                    assert left <= q-2*total+2*eta*(t-s)/2.71828+1e-9
                    hinge += 1
    return clock, hinge


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("endpoint tests, run lists, ignored intersections", interval_tests())
    print("diameter windows", rational())
    print("clock comparisons, hinge windows", paths())
