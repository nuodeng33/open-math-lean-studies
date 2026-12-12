"""Finite checks for WEIGHTED-HEIGHT-DRIFT.md. Python with -B and assertions.

The tests concern local identities, inequalities and finite accounting.
They do not certify the limiting arc comparison or a step threshold.
"""
from fractions import Fraction as Q
from itertools import product
from math import exp, isclose, log1p, sqrt
from random import Random
from verify_o8_residual_clock import dot, norm2, shifted
from verify_o8_sharper_cap import network_states


def logistic_data(m):
    e = exp(-abs(m))
    chi = e/(1+e)**2
    loss = max(-m, 0.) + log1p(e)
    return chi, loss


def evaluate(rows, state):
    a, z, beta = state
    margins = [y*dot(a, zi) for (_, y, _), zi in zip(rows, z)]
    values = [logistic_data(x) for x in margins]
    curv = [w*c for (_, _, w), (c, _) in zip(rows, values)]
    loss = sum(w*c for (_, _, w), (_, c) in zip(rows, values))
    g = tuple(sum(y*b*zi[h] for (_, y, _), b, zi in zip(rows, beta, z))
              for h in (0, 1))
    R = tuple(sum(b for b, zi in zip(beta, z) if zi[h] > 0) for h in (0, 1))
    d = sum(t*t*r for t, r in zip(a, R))
    return margins, curv, loss, g, R, d


def ordinary_rows(L, eps=1.):
    return [((1, p, c), 1 if p < c else -1,
             eps/L**2 + (1-eps)*(c == L)/L)
            for p in range(L+1) for c in range(1, L+1) if p != c]


def step_check(rows, s, t, eta, L):
    m, chi, loss, g, R, d = evaluate(rows, s)
    p, psi, loss1, g1, _, _ = evaluate(rows, t)
    B = 2*L+1
    z, zz = s[1], t[1]
    H = max(1., sqrt(norm2(s[0])), sqrt(norm2(t[0])),
            sqrt(sum(c*norm2(v) for c, v in zip(chi, z))),
            sqrt(sum(c*norm2(v) for c, v in zip(psi, zz))))
    K = 8/sqrt(min(w for _, _, w in rows))
    raw = max(max(sqrt(norm2(v)) for v in z), max(sqrt(norm2(v)) for v in zz))
    weighted = max(sqrt(norm2(v)*b) for v, b in zip(z, s[2]))
    tol = 1e-9
    unsafe = any(norm2(v) > (K*H)**2 and x*y <= 0
                 for x, y, v in zip(m, p, z))
    sq = norm2(g)
    variation = sum(b*y*dot(s[0], shifted(q, v, -1))
                    for b, (_, y, _), v, q in zip(s[2], rows, z, zz))
    assert abs(variation) <= B**2*eta*d + tol
    gap = sum((b-c)*(y-x) for b, c, x, y in zip(s[2], t[2], m, p))
    assert -tol <= gap <= eta*dot(g, shifted(g, g1, -1))+2*B*B*eta*H*H + tol
    assert loss <= log1p(1.) - dot(s[0], g) + tol
    growth = False
    if unsafe:
        assert gap >= min(w for _, _, w in rows)
        assert eta*sqrt(sq)*(sqrt(sq)+sqrt(norm2(g1))) > .1
    else:
        for i, (_, _, w) in enumerate(rows):
            crossing = m[i]*p[i] <= 0
            cap = w/4 if crossing else max(chi[i], psi[i])
            assert cap*norm2(z[i]) <= 4*K*K*H*H + tol
            assert abs(sqrt(s[2][i])-sqrt(t[2][i])) <= (
                2*B*B*K*eta*H*(sqrt(sq)+sqrt(d)) + tol)
        assert loss-loss1 >= eta*sq+variation-10*L**2*K**2*B**4*eta**2*H**2*(sq+d)-tol
        if 4*L**2*K**2*H**2*eta < 1:
            growth = True
            assert sqrt(norm2(g1)) <= sqrt(sq)+10*L**2*K*B**2*eta*H**3+tol
            assert norm2(g1) <= sq+100*L**4*K**2*B**4*eta*(H**4+H*sqrt(sq))+tol
    return unsafe, raw/H, raw/max(1., weighted), growth, sum(
        (a > 0) != (b > 0) for v, q in zip(z, zz) for a, b in zip(v, q))


def average_identity(rows, states, eta, j):
    n = len(states)-1
    mags = [abs(s[0][j]) for s in states[:-1]]
    M = max(mags)
    if M == 0 or min(mags) < M/2:
        return None
    sign = 1 if states[0][0][j] > 0 else -1
    if not all(s[0][j]*sign > 0 for s in states[:-1]):
        return None
    S = weighted = actual = diff = end = correction = 0.
    changed = False
    for i, (_, y, _) in enumerate(rows):
        beta = [s[2][i] for s in states[:-1]]
        z = [s[1][i][j]/(eta*M) for s in states]
        active = [k for k in range(n) if z[k] > 0]
        changed |= any((x > 0) != (v > 0) for x, v in zip(z, z[1:]))
        b = sum(beta[k] for k in active)/len(active) if active else beta[0]
        S += sum(beta[k] for k in active)
        weighted += b*len(active)
        coeff = [a*v/M for a, v in zip(mags, beta)]
        actual += sign*y*sum(c*(r-l) for c, l, r in zip(coeff, z, z[1:]))
        end += sign*y*(mags[0]/M)*b*(z[-1]-z[0])
        diff += sign*y*(mags[0]/M)*(beta[0]-b)*(z[-1]-z[0])
        for k in range(1, n):
            v = sign*y*(coeff[k]-coeff[k-1])*(z[-1]-z[k])
            assert v == 0 or z[k] > 0 or z[-1] > 0
            correction += v
    assert isclose(S, weighted, abs_tol=1e-10)
    assert isclose(actual, end+diff+correction, abs_tol=1e-8, rel_tol=1e-8)
    return int(changed)


def trajectories():
    rng = Random(949002)
    total = switches = intervals = changed = unsafe = growth = 0
    for L, eps in product((4, 5, 6), (.02, 1.)):
        rows = ordinary_rows(L, eps)
        for case in range(60):
            a = tuple(rng.uniform(-2, 2) for _ in range(2))
            u = tuple(tuple(rng.uniform(-1, 1) for _ in range(3)) for _ in range(2))
            eta = .002 if case < 50 else 1e-12
            states = list(network_states(rows, a, u, eta))
            for s, t in zip(states, states[1:]):
                bad, _, _, check, flips = step_check(rows, s, t, eta, L)
                growth += int(check)
                total += 1
                switches += flips
                unsafe += bad
            for j in (0, 1):
                value = average_identity(rows, states, eta, j)
                if value is not None:
                    intervals += 1
                    changed += value
    assert changed > 0 and growth > 0 and unsafe == 0
    return total, switches, intervals, changed, growth


def exceptional_steps():
    # Only (0,L) is active. A negative readout is sent to a positive
    # one by one simultaneous update. The positive branch starts with
    # that same giant activation at an already correct readout.
    bad = light = 0
    for L, d, mag in product((4, 5, 6), (15, 20, 25), (1., 2., 3.)):
        rows = ordinary_rows(L)
        eta = 2.**-d
        peak = 2*mag*L*L/eta
        u = ((-2*peak*(L-.5), -2*peak, 2*peak), (-1., 0., 0.))
        for sign in (-1, 1):
            it = network_states(rows, (mag*sign, 0.), u, eta)
            b, ratio, weighted, _, _ = step_check(rows, next(it), next(it), eta, L)
            assert ratio > 10**5 and b == (sign == -1)
            if b:
                bad += 1
            else:
                assert weighted > 10**5
                light += 1
    return bad, light


def removals():
    tests = paid = exceptions = 0
    for n in range(1, 8):
        for high in product((False, True), repeat=n+1):
            allowed = [k for k in range(n) if high[k] or high[k+1]]
            for word in product((False, True), repeat=len(allowed)):
                unsafe = {k for k, bit in zip(allowed, word) if bit}
                used = set()
                p = bills = 0
                while p < n:
                    if not high[p]:
                        p += 1
                        continue
                    q = p+1
                    while q < n and high[q]:
                        q += 1
                    block = set(range(max(0, p-1), q))
                    if p == 0 or unsafe & block:
                        assert not used & block
                        used |= block
                        if p > 0 and q < n:
                            bills += 1
                        else:
                            exceptions += 1
                    p = q
                if not high[n-1] and n-1 in unsafe:
                    assert n-1 not in used
                    used.add(n-1)
                assert unsafe <= used
                starts = [k for k in range(n)
                          if k not in used and (k == 0 or k-1 in used)]
                assert len(starts) <= bills+3
                assert all(not high[k] for k in starts)
                paid += bills
                tests += 1
    return tests, paid, exceptions


def powers_and_rises():
    count = tests = 0
    for h, c, k in product((1, 2, 5, 2**45), (Q(1, 4), Q(1, 64)), (2, 19)):
        N = k*h**4
        gamma = c/h**2
        eta = c**2/(k**2*h**8)
        assert eta**2*h**4*N**3 <= c**2
        assert eta*N <= c*gamma
        eta = c**4/(k**3*h**9)
        # (19) with right side c and w^2 <= k^2 H^3
        assert eta*k*k*h**3 <= c/2
        assert c*c/(4*eta**2*k**2*h**3) >= h**6/eta
        # Growth from w^2 <= k^2 H^3/4 to w^2 > k^2 H^3
        # at increments <= k eta H^4, losing one pre-step.
        length = 3*k/(4*eta*h)
        assert (length-1)*(k*k*h**3)/4 >= k**3*h*h/(8*eta)
        count += 1
    # Normalized M=1. Test large-gate positive work for every prescribed
    # rise with conserved radial square up to a small tolerance.
    for v0, x, tol, z0, shift, off in product(
            (2, 4, 20), (Q(4, 3), Q(3, 2), Q(5, 3)),
            (Q(1, 1000), -Q(1, 1000)), (10, 100, 10000),
            (Q(1, 1000), -Q(1, 1000)), (0, Q(1, 1000))):
        v2 = v0*v0+1-x*x+tol
        assert Q(v0*v0, 4) < v2 <= v0*v0
        z = z0+shift
        partner = (z0+off)/v0
        assert x*z-v0*partner >= x*z/5
        tests += 1
    return count, tests


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("steps, gate changes, averaging intervals, switched, growth checks", trajectories())
    print("unsafe and light giant-gate examples", exceptional_steps())
    print("run words, payable and endpoint runs", removals())
    print("power and rise checks", powers_and_rises())
