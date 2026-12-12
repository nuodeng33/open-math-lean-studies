"""Exact fixed-mask contact filters at L=4 and numerical scalar tests."""
from collections import Counter
from itertools import product
from math import exp
from random import Random

from verify_o8_fixed_mask_cones import (
    all_points, bits, common, index_rays, masks, merged, neg, pos, rays,
)
from verify_o8_residual_clock import dot, norm2, shifted, simulate


def score(A, B, F, p, q, full):
    # 0 fails the preceding cone test, 1 passes only that test.
    # Bits 1 and 2 stand for a vanishing or an opposite contact.
    E = B & ~A
    bad = E & F
    wrong = A & ~F
    if not E or wrong & ~B:
        return 0
    plus = (A, B, A & B & F)
    minus = (all_points ^ A, all_points ^ B, wrong)
    cone = common(q+p, plus+minus, full)
    for row, mask in zip(p+q, plus+minus):
        if any(not (cone & row[i]) for i in bits(mask)):
            return 0
    strong_wrong = partner_wrong = shared = 0
    for i in bits(wrong):
        strong_wrong |= p[0][i]
        partner_wrong |= p[1][i]
    for i in bits(A & B):
        shared |= p[1][i]
    status = 0
    for e in ([None] if bad else bits(E)):
        if bad:
            cand = common([p[1]], [bad], cone)
            if not cand & partner_wrong:
                continue
        else:
            cand = cone & ~p[1][e]
            if not cand & shared or not merged(A, B, F, E, e):
                continue
        status |= 1
        for i in bits(A):
            # For i outside B the product V_i is already nonpositive.
            if cand & strong_wrong & ~p[0][i] & ~p[1][i]:
                status |= 2
        for w in bits(wrong):
            face = cand & ~(p[2][w] | q[2][w])
            if not face & p[0][w]:
                continue
            for c in bits(A & B & F):
                if face & ~(p[2][c] | q[2][c]) & p[0][c]:
                    status |= 4
    return status


def enumerate_masks():
    masks4 = masks()
    lines = rays()
    full = (1 << (2*len(lines)))-1
    index = index_rays(lines)
    states = {(a, b, s): score(a, b, s, index[:3], index[3:], full)
              for a, b, s in product(masks4, masks4, (pos, neg))}
    ordered = {}
    for a, b in product(masks4, repeat=2):
        r = 0
        for i, j in ((a, b), (b, a)):
            for s in (pos, neg):
                r |= states[i, j, s]
        ordered[a, b] = r
    print("orientations", dict(Counter(states.values())))
    print("ordered pairs", dict(Counter(ordered.values())))
    print("excluded examples", [(hex(a), hex(b)) for (a,b),r in ordered.items()
                                if a < b and r == 1][:6])
    assert sum(v > 0 for v in states.values()) == 4830
    assert sum(v > 1 for v in states.values()) == 4767
    assert sum(v > 0 for v in ordered.values()) == 7228
    assert sum(v > 1 for v in ordered.values()) == 7102
    assert Counter(states.values()) == {0: 30548, 1: 63, 3: 2364, 5: 594, 7: 1809}
    assert Counter(ordered.values()) == {0: 10461, 1: 126, 3: 3206, 5: 1048, 7: 2848}
    assert ordered[0x81, 0x2481] == 1


def scalar_tests():
    rng = Random(711544)
    count = ratios = 0
    for _ in range(2000):
        b = rng.uniform(.5, 1.5)
        v = 10**rng.uniform(-4, 4)
        for sign in (1, -1):
            def residual(t):
                x = exp(-t*v)
                return (x if sign > 0 else 1)/(1+x)
            # v^2 exp(-v/2) <= 16/e^2 < 3 for v>=0.
            assert v*abs(residual(b)-residual(1)) <= 3*abs(b-1)+1e-10
            count += 1
    for L in (4, 5, 6):
        rows = [((1, p, c), 1 if p < c else -1, 1/L**2)
                for p in range(L+1) for c in range(1, L+1) if p != c]
        B = 2*L+1
        for _ in range(8):
            u = tuple(tuple(rng.uniform(-.2, 1.) for j in range(3)) for i in range(2))
            a = tuple(rng.uniform(-2, 2) for i in range(2))
            states, _, _ = simulate(rows, 1., .001, a, u)
            for k, first in enumerate(states):
                for last in states[k+1:]:
                    if any((u > 0) != (v > 0) for x, y in zip(first.z, last.z)
                           for u, v in zip(x, y)):
                        continue
                    lhs = 0.
                    masses = [[0., 0.], [0., 0.]]
                    for i, (x, y, weight) in enumerate(rows):
                        m = y*dot(first.z[i], first.a)
                        n = y*dot(last.z[i], last.a)
                        b, d = first.beta[i], last.beta[i]
                        lhs += (b-d)*(n-m)
                        if m >= 0 and n >= 0 and b <= 2*d and d <= 2*b:
                            assert abs(n-m) <= 1.1
                            ratios += 1
                        for j in range(2):
                            if first.z[i][j] > 0:
                                masses[0][j] += b
                                masses[1][j] += d
                    upper = dot(shifted(last.a, first.a, -1),
                                shifted(first.g, last.g, -1))
                    for j in range(2):
                        du = norm2(shifted(first.u[j], last.u[j], -1))**.5
                        upper += B*du*(abs(first.a[j])+abs(last.a[j]))*sum(r[j] for r in masses)
                    assert -1e-12 <= lhs <= upper+1e-9
                    count += 1
    print("scalar and trajectory tests, comparable residuals", count, ratios)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    scalar_tests()
    enumerate_masks()
