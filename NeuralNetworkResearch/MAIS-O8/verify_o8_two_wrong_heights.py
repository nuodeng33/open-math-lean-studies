"""Exact and numerical checks for TWO-WRONG-HEIGHTS.md.

Use python -B with assertions enabled. These are finite lemmas and
accounting tests only. The deterministic sample paths are not claimed
to realize late states in the compactness arguments.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random
from verify_o8_residual_clock import simulate, dot, norm2, shifted


def positive(x):
    return max(x, 0)


def corners():
    hits = 0
    for L in range(4, 9):
        data = [(p, c) for p in range(L+1) for c in range(1, L+1) if p != c]
        for b, x, y in product(range(-5, 6), repeat=3):
            t = y-x
            P = max(0, max(b+p*x+c*y for p, c in data if p < c))
            N = max(0, max(b+p*x+c*y for p, c in data if p > c))
            if P:
                assert t >= -N or b+t >= -L*N
            if N:
                assert t <= P and b+t <= 2*P
            hits += 1
    return hits


def discrepancy():
    """Test both discrepancy estimates even with moving denominators.

    Use two independent pairs of abstract gates at the two label
    maximizers. At a nonpositive margin the corresponding gate has
    residual at least half its weight, just as for a logistic residual.
    """
    eta = Q(1, 512)
    count = large = 0
    for x, y, z, w in product((-2, -1, 1, 2), (-2, -1, 1, 2),
                              (1000, 10**5, 10**8), (1000, 10**5, 10**8)):
        v = [z, w]
        wrong = Q(min(v), 32)
        for r, s in product((Q(1, 8), Q(1, 4), Q(1, 2)), repeat=2):
            if (z*x-wrong*y <= 0 and r < Q(1, 4)) or (w*y-wrong*x <= 0 and s < Q(1, 4)):
                continue
            # x,y are oriented, the two labels have opposite orientations.
            inc = [eta*(r*z-s*wrong), eta*(s*w-r*wrong)]
            before = [positive(-x), positive(-y)]
            after = [positive(-t) for t in shifted((x, y), inc, 1)]
            cost = norm2(inc)
            assert norm2(after)-norm2(before) <= -eta*dot(before, v)/16 + cost
            for a, b in product((-3, 2), repeat=2):
                h = [z+a*eta, w+b*eta]
                change = sum(f*f/t-Q(e*e,u) for e, f, t, u in zip(before, after, h, v))
                assert change <= -eta*sum(before)/16 + 2*cost/min(v)
                count += 1
                large += int(max(v) >= 1000*min(v))
    return count, large


def proper_prefixes():
    """Check the proper signed square and hidden displacement identities."""
    rng = Random(84137)
    counts = [0, 0, 0]
    for L, eps, scale in product((4, 5, 6), (.1, 1.), (.3, 2., 10.)):
        rows = [((1, p, c), 1 if p < c else -1, eps/L**2+(1-eps)*(c == L)/L)
                for p in range(L+1) for c in range(1, L+1) if p != c]
        B = 2*L+1
        eta = .01
        for _ in range(9):
            u0 = tuple(tuple(scale*rng.gauss(0, 1) for _ in range(3)) for _ in range(2))
            a0 = tuple(rng.gauss(0, 1) for _ in range(2))
            states, _, _ = simulate(rows, scale, eta, a0, u0)
            for orient, j in product((1, -1), (0, 1)):
                base = positive(orient*a0[j])**2
                radial = initial = squares = err = proper = bad = 0.
                d = (0., 0., 0.)
                q = 0.
                for s, f in zip(states, states[1:]):
                    a = s.a[j]
                    da = f.a[j]-a
                    q += da*da
                    du = shifted(f.u[j], s.u[j], -1)
                    mass = sum(beta for z, beta in zip(s.z, s.beta) if z[j] > 0)
                    if a*orient > 0:
                        proper += eta*abs(a)*mass
                        radial += 2*a*da
                        initial += dot(u0[j], du)
                        squares += norm2(du)
                        correction = shifted(shifted(s.u[j], u0[j], -1), d, -1)
                        err += dot(correction, du)
                        d = shifted(d, du, 1)
                    else:
                        bad += eta*abs(a)*mass
                    val = positive(orient*f.a[j])**2 - base - radial
                    assert -1e-8 <= val <= q+1e-8
                    assert abs(radial-2*(initial+err)-norm2(d)+squares) < 1e-8
                    assert abs(err) <= B*B*bad*proper+1e-8
                    assert proper**2/2 <= norm2(d)+1e-8
                    counts[0] += 1
                    counts[1] += int(proper > 0 and bad > 0)
                    counts[2] += int(abs(err) > 1e-9)
    assert min(counts) > 0
    return counts


def charging():
    overlap = chains = 0
    for f, K, Z in product((23, 30, 1024), (2, 100), (100, 10000, 10**30)):
        charge = sum(Q(f**i, Z) for i in range(200) if K*f**i <= 2*Z)
        assert charge <= Q(2*f, K*(f-1))
        overlap += 1
    # Codes 0,1 stand for a nongood excursion and a failed incoming edge,
    # respectively. 2 continues the preceding chain.
    for n in range(1, 10):
        for bits in product(range(3), repeat=n):
            faults = len(bits)-bits.count(2)
            groups = 0
            for i, v in enumerate(bits):
                if v and (not i or not bits[i-1] or v == 1):
                    groups += 1
            assert groups <= 1+faults
            chains += 1
    for c in (1, 20, 500, 10**4):
        f = 4*(c+10)
        assert Q(1+c*f, f*f) < Q(1, 2)
    return overlap, chains


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("opposite-label comparisons", corners())
    print("discrepancy, high ratios", discrepancy())
    print("proper identities, mixed prefixes, nontrivial cross terms", proper_prefixes())
    print("weighted sums, chain words", charging())
