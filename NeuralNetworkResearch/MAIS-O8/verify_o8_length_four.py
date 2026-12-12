"""Exact endpoint sieve for the length-four selection formula.
The tests cover the ray classifications, signs and fixed algebraic data.
No numerical finite-time simulation is used to infer convergence.
"""
from fractions import Fraction as Q
from verify_o8_bounded_offsets import dot, multitied, param_single
from verify_o8_mixed_triple import verify as verify_mixed
from verify_o8_neutral import check_grads, check_pair
from verify_o8_near_critical import endpoint_data, pair_algebra
from verify_o8_positive_ties import test_ray


def single():
    rows, degenerate = param_single(4)
    assert not degenerate and len(rows) == 15
    primary = []
    for (b, p, c), sign, r, s, (lo, hi, lc, hc) in rows:
        X = [(2-p)*(r[0]+e*r[1])-c*(s[0]+e*s[1]) for e in (lo, hi)]
        if max(X) >= 0:
            primary.append(((b, p, c), sign, lo, hi, lc, hc))
            assert X[0] == 0 < X[1] and 11*r[1] == 3*s[1] < 0
            assert r[0] == s[0] == 0
        else:
            assert max(X) < 0
    assert primary == [((1, 0, 3), -1, 0, 1, False, True)]
    print("15 weak opposite-slope intervals; only the primary one can reach nonnegative probe")


def multiple():
    count, support, roots, persistent = multitied(4)
    assert (count, support, len(roots), persistent) == (134, 5, 19, [(16, -1, -4)])
    eligible = [(e, u) for e in sorted(roots) for u in roots[e] if dot(u, (1, 2, 0)) >= 0]
    assert len(eligible) == 12
    mixed = [(e, u) for e, u in eligible if e == Q(4, 11)]
    assert mixed == [(Q(4, 11), (-2, 1, 0))]
    positive = [(e, u) for e, u in eligible if e != Q(4, 11)]
    assert [e for e, u in positive if e >= Q(28, 55)] == [Q(6, 11), Q(12, 17), Q(24, 29)]
    pairs = sum(test_ray(4, u, e) for e, u in positive)
    assert pairs == 80+24+64+8
    print("nonnegative isolated rays:", len(eligible), "positive multiple-tie tests:", pairs)


if __name__ == "__main__":
    endpoint_data()
    pair_algebra()
    single()
    multiple()
    verify_mixed()
    check_grads()
    check_pair()
    print("length-four endpoint sieve passed")
