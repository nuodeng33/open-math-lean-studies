"""Finite checks for SHARPER-CAP-DRIFT.md. Run with assertions enabled.

The variable-weight paths are prescribed on one row, the logistic paths
are simultaneous network updates, and the powers are checked exactly.
None of these computes a uniform sufficient step threshold.
"""
from fractions import Fraction as Q
from itertools import product
from math import ceil, log, sqrt
from random import Random

from verify_o8_polynomial_cap import partitions
from verify_o8_residual_clock import dot, norm2, shifted, residual_factor


def project(w, normals):
    basis = []
    for h in normals:
        v = tuple(map(Q, h))
        for x in basis:
            v = shifted(v, x, -dot(v, x)/norm2(x))
        if norm2(v):
            basis.append(v)
            if len(basis) == 3:
                break
    r = w
    for x in basis:
        r = shifted(r, x, -dot(r, x)/norm2(x))
    return r, len(basis)


def signed_gradient(active, weights, xs, labels):
    return tuple(sum((weights[i]*labels[i]*xs[i][d] for i in active), Q(0))
                 for d in range(3))


def exact_paths():
    rng = Random(474027)
    checked = minimum = switches = active_ends = 0
    ranks = [0]*4
    for s in (1, -1):
        for case in range(140):
            L = 4
            xs = [(1, p, c) for p in range(L+1) for c in range(1, L+1) if p != c]
            labels = [s*(1 if p < c else -1) for _, p, c in xs]
            weights = [Q(1, 32*2**rng.randrange(11)) for x in xs]
            T = 12
            b = [[w*Q(1000+rng.randrange(-3, 4), 1000) for w in weights]
                 for _ in range(T)]
            w = [tuple(Q(rng.randrange(-24, 25), 64) for _ in range(3))]
            z, masks, mass, delta = [], [], [], []
            for k in range(T+1):
                z.append(tuple(max(Q(0), dot(x, w[k])) for x in xs))
                masks.append({i for i, height in enumerate(z[k]) if height > 0})
                mass.append(sum((weights[i] for i in masks[k]), Q(0)))
                if k < T:
                    delta.append(signed_gradient(masks[k], b[k], xs, labels))
                    w.append(shifted(w[k], delta[-1], 1))
            switches += sum(masks[k] != masks[k+1] for k in range(T))
            for _ in range(8):
                a, e = sorted(rng.sample(range(T+1), 2))
                length = sum(sqrt(norm2(x)) for x in delta[a:e])
                disp = shifted(w[e], w[a], -1)
                assert sqrt(norm2(disp)) + 1e-12 >= length/(9*sqrt(2))
                refs = [signed_gradient(masks[k], b[a], xs, labels) for k in range(a, e+1)]
                change = dot(refs[-1], w[e])-dot(refs[0], w[a])
                gain = correction = Q(0)
                for k in range(a, e):
                    for i, lab in enumerate(labels):
                        gain += lab*b[k][i]*(z[k+1][i]-z[k][i])
                        if k > a:
                            term = lab*(b[k][i]-b[k-1][i])*(z[e][i]-z[k][i])
                            assert not term or i in masks[k] or i in masks[e]
                            correction += term
                assert gain-change == correction
                changed = set.union(*masks[a:e+1])-set.intersection(*masks[a:e+1])
                normals = [xs[i] for i in changed]
                ph, rank = project(refs[0], normals)
                ranks[rank] += 1
                assert all(project(h, normals)[0] == ph for h in refs)
                pa, _ = project(w[a], normals)
                pe, _ = project(w[e], normals)
                rem = dot(refs[-1], shifted(w[e], pe, -1))-dot(refs[0], shifted(w[a], pa, -1))
                assert change == dot(ph, shifted(pe, pa, -1))+rem
                r = min(mass[a:e+1])
                left = next(k for k in range(a, e+1) if mass[k] == r)
                right = next(k for k in range(e, a-1, -1) if mass[k] == r)
                assert r not in mass[a:left]+mass[right+1:e+1]
                if r == mass[a] == mass[e]:
                    minimum += 1
                    active_ends += int(r > 0)
                    assert float(r)*(e-a) <= 2*length+1e-12
                    assert sum(norm2(x) for x in refs[::e-a]) <= 2*(10*r)**2
                checked += 1
    assert min(ranks) and switches and active_ends
    return checked, ranks, switches, minimum, active_ends


def network_states(xs, a, u, eta):
    for _ in range(15):
        z = [tuple(max(0., dot(x, v)) for v in u) for x, _, _ in xs]
        beta = [weight*residual_factor(y*dot(z_i, a))
                for (_, y, weight), z_i in zip(xs, z)]
        yield a, z, beta
        g = [sum(b*y*z_i[h] for (_, y, _), z_i, b in zip(xs, z, beta))
             for h in range(len(a))]
        updated = []
        for h, value in enumerate(a):
            vec = (0., 0., 0.)
            for (x, y, _), z_i, b in zip(xs, z, beta):
                if z_i[h] > 0:
                    vec = shifted(vec, x, y*b)
            updated.append(shifted(u[h], vec, eta*value))
        u, a = updated, shifted(a, g, eta)


def actual_updates():
    rng = Random(350831)
    checked = flips = 0
    for L, eps, width in product((4, 5, 6), (.02, .8), (1, 2, 4)):
        xs = [((1, p, c), 1 if p < c else -1, eps/L**2+(1-eps)*(c == L)/L)
              for p in range(L+1) for c in range(1, L+1) if p != c]
        B = 2*L+1
        eta = .002
        for rep in range(16):
            a = tuple(rng.gauss(0, .7) for _ in range(width))
            u = tuple(tuple(rng.gauss(0, .7) for _ in range(3)) for _ in a)
            states = list(network_states(xs, a, u, eta))
            for s, e in zip(states, states[1:]):
                H = max(1., sqrt(norm2(s[0])), sqrt(norm2(e[0])),
                        *(max(z) for z in s[1]+e[1]))
                for i, (z, z1) in enumerate(zip(s[1], e[1])):
                    step = abs(dot(s[0], z)-dot(e[0], z1))
                    assert step <= width*(1+B*B)*eta*H*H+1e-12
                    assert abs(log(s[2][i])-log(e[2][i])) <= step+1e-12
                    flips += sum((x > 0) != (y > 0) for x, y in zip(z, z1))
                    checked += 1
    assert flips
    return checked, flips


def powers():
    tests = 0
    for h, c, a in product((1, 2, 3, 100, 2**20), (Q(1, 3), Q(1, 32)),
                           (2, 17, 2**15)):
        t, gamma = c/h**4, c/h**2
        n = 2*ceil(a/t**2)
        eta = c**4/(4*a*h**10)
        assert eta*h*h*n <= c*c
        assert eta*n <= c*gamma
        assert eta <= gamma
        assert (t+eta*h*h)*h**4 <= 2*c
        assert eta**2*n**2 <= c**4
        assert eta*h**6 <= c/h**4
        assert t**-3 <= n*n
        tests += 1
    return tests


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("quiet partitions", partitions())
    print("exact paths: intervals, ranks, switches, minima, live minima", exact_paths())
    print("actual updates: input comparisons and changed gates", actual_updates())
    print("power tests", powers())
