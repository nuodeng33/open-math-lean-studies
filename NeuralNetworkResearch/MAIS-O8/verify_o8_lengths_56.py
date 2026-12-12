"""Finite verification of length-five and length-six endpoint reductions.
Use Python 3 with assertions enabled. The word sieve has a separate replay.
"""
from contextlib import redirect_stdout
from fractions import Fraction as Q
from io import StringIO
from verify_o8_bounded_offsets import (
    add, cross, data, dot, intersect, mul, multitied, n2, param_single,
)
from verify_o8_period_two import single_ties
from verify_o8_positive_ties import test_ray
from verify_o8_switch_entropy import mixed_rows
from verify_o8_effective_step import certificate


def singles(L):
    D = data(L)
    rows, degenerate = param_single(L)
    assert not degenerate
    assert single_ties(L) > 0  # all sectors, before the slope or probe tests
    probe = (1, 3, 0)
    equal = []
    tested = 0
    positive_signs = []
    for X, sign, r, t, interval in rows:
        _, p, c = X
        def ray(e):
            x = r[0]+e*r[1]
            y = t[0]+e*t[1]
            return (-p*x-c*y, x, y)
        lo, hi, lc, hc = interval
        a = dot(ray(0), probe)
        b = dot(ray(1), probe)-a
        band = intersect([(a, b, False), (-lo, 1, not lc), (hi, -1, not hc)])
        if band is None:
            continue
        tested += 1
        if sign > 0:
            positive_signs.append(band)
        lo, hi, lc, hc = band
        ref = ray((lo+hi)/2)
        active = [(x, y) for x, y in D if dot(x, ref) > 0]
        assert [x for x, _ in D if dot(x, ref) == 0] == [X]

        def wt(e, x):
            return e + (1-e)*L*int(x[2] == L)

        def grad(e):
            g = tuple(sum(-sign*wt(e, x)*y*x[k] for x, y in active) for k in range(3))
            return g, add(g, mul(wt(e, X), X))

        # Uniform sign of g0.g1 on the closed interval by a quadratic minimum.
        v, w = grad(lo)
        v1, w1 = grad(hi)
        dv, dw = add(v1, mul(-1, v)), add(w1, mul(-1, w))
        A, B, C = dot(dv, dw), dot(dv, w)+dot(v, dw), dot(v, w)
        assert C >= 0 and A+B+C >= 0
        if C == 0:
            assert not lc and (B > 0 or B == 0 and A > 0)
        if A+B+C == 0:
            assert not hc and (2*A+B < 0 or 2*A+B == 0 and A > 0)
        if A > 0 and 0 < -B < 2*A:
            assert 4*A*C > B*B

        def linear(e):
            h, k = grad(e)
            return dot(add(h, k), X)
        l0, l1 = linear(0), linear(1)
        if l0 == l1:
            if l0 == 0:
                # Constant ray in this case, all active weights proportional to e.
                assert all(x[2] != L for x, _ in active) and X[2] != L
                assert ray(0) == (0, 0, 0)
                e = (lo+hi)/2
            else:
                continue
        else:
            e = Q(-l0, l1-l0)
        if not ((lo < e or lo == e and lc) and (e < hi or e == hi and hc)):
            continue
        g0, g1 = grad(e)
        assert n2(g0) == n2(g1) and dot(g0, X) < 0 < dot(g1, X)
        u = ray(e)
        V = tuple(sum(wt(e, x)*dot(u, x)*x[k] for x, _ in active) for k in range(3))
        ell = lambda g: add(g, mul(-n2(g)/dot(g, X), X))
        assert dot(g0, V) < dot(g1, V) < 0
        assert dot(ell(g0), V) > 0 > dot(ell(g1), V)
        equal.append((X[1:], str(e) if l0 != l1 else "all"))
    print("L", L, "weak sectors", len(rows), "possible nonnegative probe", tested)
    print("equal-norm strict opposite cases", equal)
    print("positive readout candidate intervals", positive_signs)
    assert (len(rows), tested, len(equal)) == {5: (33, 5, 4), 6: (57, 9, 5)}[L]


def multiple(L):
    D = data(L)
    probe = (1, 3, 0)
    n, support, roots, persistent = multitied(L)
    expected = [(9, -1, -4)] + ([(10, -1, -3)] if L == 5 else [])
    assert sorted(persistent) == sorted(expected)
    mixed = {(e, u) for e, u, _, _ in mixed_rows(L)}
    unmatched = []
    count = fan = tests = 0
    # The finite lower weight bound at min(roots) suffices for every
    # isolated ray. It does not specify a step for the entropy argument.
    common_step = certificate(L, min(roots))
    for e, rays in sorted(roots.items()):
        for u in rays:
            if dot(u, probe) < 0:
                continue
            count += 1
            ties = [(x, y) for x, y in D if dot(x, u) == 0]
            if all(y == 1 for x, y in ties):
                fan += 1
                with redirect_stdout(StringIO()):
                    tests += test_ray(L, u, e, common_step_power=common_step)
            elif (e, u) not in mixed:
                unmatched.append((str(e), u))
    assert count == fan + len(mixed) + len(unmatched)
    print("L", L, "rays", n, "supporting", support, "isolated with nonnegative probe", count)
    print("positive only", fan, "mask tests", tests, "mixed doubles", len(mixed))
    assert (n, count, fan, tests, len(mixed)) == {
        5: (314, 33, 24, 488, 6), 6: (640, 73, 52, 1232, 16)
    }[L]
    assert unmatched == {
        5: [("1/3", (-3, 1, 0)), ("15/31", (-2, 1, 0)), ("100/119", (-5, 2, 1))],
        6: [("9/20", (-3, 1, 0)), ("6/11", (-2, 1, 0)), ("6/7", (32, -2, -5)),
            ("72/83", (-5, 2, 1)), ("9/10", (21, -1, -3))]
    }[L]
    print("unclassified by these tests", unmatched)


if __name__ == "__main__":
    for length in (5, 6):
        singles(length)
        multiple(length)
