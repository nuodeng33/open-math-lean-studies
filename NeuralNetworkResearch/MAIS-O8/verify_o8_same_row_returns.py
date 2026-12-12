"""Finite checks for SAME-ROW-RETURNS.md. Enable assertions and use -B.

The projected identities hold at any step size. The examples do not
claim to meet the small-step constants or to realize recurrent marks.
"""
from fractions import Fraction as Q
from itertools import product
from math import e, sqrt
from random import Random
from verify_o8_residual_clock import dot, shifted, norm2, simulate


def crossing():
    """Use exact segment coefficients and one common fractional slack."""
    count = 0
    for L in range(4, 14):
        labels = {s: [(p, c) for p in range(L+1) for c in range(1, L+1)
                      if s*(c-p) > 0] for s in (1, -1)}
        slack = Q(1, 20*L)
        for side, top in product((1, -1), (True, False)):
            pair = {1: (L-1, L), -1: (L, L-1)} if top else {1: (0, 1), -1: (2, 1)}
            P, N = pair[side], pair[-side]
            for k, x in product(labels[-side], labels[side]):
                if k == N or x == P:
                    continue
                u, w = (2*L-1-sum(y) if top else y[1]-1 for y in (k, x))
                d, f = (abs(y[0]-y[1]) for y in (k, x))
                den = w*(1+d)+u*(1+f)
                a, b = den-2*w, den-2*u
                assert 0 < a <= den and 0 <= b <= den and a+b >= den
                assert all(a*P[j]+(den-a)*k[j] == b*N[j]+(den-b)*x[j]
                           for j in (0, 1))
                # If W(x)<=slack*m, the upper bound on W(k) is stricter
                # than -(1+slack)*m, or the constraints contradict directly.
                assert a+b-slack*(den-b) > (1+slack)*(den-a)
                count += 1
    return count


def orientations():
    """Both signs reversed cannot preserve strict margins on the two anchors."""
    count = 0
    for p, q, r, s in product(range(5), repeat=4):
        for a, b in product(range(1, 4), repeat=2):
            if a*p <= b*q or a*r >= b*s:
                continue
            for t, w in product((1, -1, 3, -3), repeat=2):
                if t > 0 and w < 0:
                    continue
                assert t*p+w*q <= 0 or t*r+w*s >= 0
                count += 1
    return count


def basis(inputs):
    out = []
    for x in inputs:
        y = tuple(x)
        for v in out:
            y = shifted(y, v, -dot(v, y))
        if norm2(y) > 1e-14:
            out.append(tuple(a/sqrt(norm2(y)) for a in y))
    return out


def proj(v, B):
    w = (0., 0., 0.)
    for x in B:
        w = shifted(w, x, dot(v, x))
    return w


def check(rows, states, eta, working, boundary):
    start = states[0]
    used = [set(), set()]
    costs = [0, 0, 0]
    trace = []
    for s, f in zip(states, states[1:]):
        v = [(0., 0., 0.), (0., 0., 0.)]
        split = [0., 0., 0.]
        omitted = negative = 0.
        for i, ((x, y, weight), z0, z, beta) in enumerate(zip(rows, start.z, s.z, s.beta)):
            active = [j for j in range(2) if z[j] > 0]
            if not active:
                continue
            j = active[0]
            if len(active) == 2 or j not in working:
                group = 0
                omitted += beta
            elif z0[j] <= boundary:
                group = 1
                v[j] = shifted(v[j], x, eta*s.a[j]*y*beta)
                used[j].add(x)
            else:
                group = 2
            costs[group] += 1
            margin = y*dot(s.a, z)
            split[group] += eta*beta*margin
            negative += beta*max(0., -margin)
        # Signed decomposition and bounds on the error terms.
        assert negative <= 1/e+sqrt(norm2(s.a)*norm2(s.g))+1e-8
        assert abs(sum(split)-eta*dot(s.a, s.g)) < 1e-8
        assert abs(split[1]-sum(dot(s.u[j], v[j]) for j in working)) < 1e-8
        assert abs(norm2(f.a)-norm2(s.a)-2*sum(split)-eta**2*norm2(s.g)) < 1e-7
        min2 = min(s.a[h]**2 for h in range(2) if h not in working) if len(working)==1 else norm2(s.a)
        assert omitted*min2 <= s.W+1e-9
        trace.append((s, f, v, split))
    # Full span of the small exclusive increments. Test every prefix.
    B = [basis(xs) for xs in used]
    base = sum(norm2(proj(start.u[j], B[j])) for j in working)
    radial = correction = squares = 0.
    for s, f, v, split in trace:
        radial += split[1]
        for j in working:
            du = shifted(f.u[j], s.u[j], -1)
            err = shifted(du, v[j], -1)
            correction += dot(proj(s.u[j], B[j]), err)
            squares += norm2(proj(du, B[j]))
        diff = sum(norm2(proj(f.u[j], B[j])) for j in working)-base
        assert abs(diff-2*radial-2*correction-squares) < 1e-7
    return costs, len(trace)


def trajectories():
    rng = Random(17016)
    hits = [0, 0, 0]
    prefixes = changes = 0
    for L, eps, scale in product((4, 5, 6), (.1, 1.), (.1, 1., 8.)):
        rows = [((1, p, c), 1 if p<c else -1, eps/L**2+(1-eps)*(c==L)/L)
                for p in range(L+1) for c in range(1, L+1) if p != c]
        for _ in range(6):
            u = tuple(tuple(rng.gauss(0, scale) for _ in range(3)) for _ in range(2))
            a = tuple(rng.gauss(0, 1.) for _ in range(2))
            eta = .003
            states, flips, _ = simulate(rows, scale, eta, a, u)
            changes += flips
            for work in ((0,), (1,), (0, 1)):
                counts, n = check(rows, states, eta, work, scale*2)
                hits = [x+y for x, y in zip(hits, counts)]
                prefixes += n
    assert min(hits)>0 and changes>0
    return hits, prefixes, changes


def cuts():
    """The endpoint identities in section 6, with exact readout increments."""
    states = [(Q(x), Q(y)) for x, y in product((-3, -1, 1, 4), repeat=2)]
    states += [(Q(1, 10), Q(1, 5)), (Q(1001, 1000), Q(1))]
    eta, C = Q(1, 10**7), Q(7)
    jumps = drops = 0
    for a, b, c in product(states, repeat=3):
        ab, bc = shifted(b, a, -1), shifted(c, b, -1)
        loss = max(0, -dot(a, ab)) + max(0, -dot(b, bc))
        assert norm2(a) <= norm2(c)+2*loss
        assert C*norm2(b) <= 2*C*norm2(a)+2*C*norm2(ab)
        if 10000*norm2(ab) > norm2(a):
            assert C*norm2(b) <= 101**2*C*norm2(ab) <= norm2(ab)/(8*eta)
            jumps += 1
        if 4*norm2(c) < norm2(b):
            assert 2*loss >= 3*norm2(c)
            drops += 1
    return jumps, drops


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("large-jump, drop comparisons", cuts())
    print("crossings, sign comparisons", crossing(), orientations())
    print("omitted/small/large, prefixes, mask changes", trajectories())
