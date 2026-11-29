"""Exact rational controls for the seven-parameter inverse."""
from fractions import Fraction as Q
from random import Random

from recover import bases, divide_pivots, FINAL, GuardZero, forward, recover, recover_six, vector
from square_inverse import check_prefix, prefix_guard


def witness(seed):
    rng = Random(seed)
    def q():
        return Q(rng.randrange(-7, 8), rng.randrange(1, 6))
    c = vector(8, {i: q() for i in (0, 1, 2, 3, 4, 5, 6)})
    d = vector(12, {i: q() for i in (0, 1, 2, 3, 4, 5, 6, 8, 9, 10)})
    c[8], d[12] = Q(1), Q(1)
    d[7] = c[3] + c[6]*d[9] + c[5]*d[10] - 2*c[6]*c[5]
    return c, d, [q() for _ in range(14)]


def free(c, d):
    return [c[6], c[5], c[4], c[2], c[1], d[8], d[4]]


def test_forward_recovery():
    for seed in range(12):
        c, d, coeff = witness(seed)
        # Force the final high pivot nonzero for these round-trip examples.
        coeff[-1] = Q(seed+1, 3)
        check_prefix(c, d)
        p = forward(c, d, coeff)
        z = recover(p, free(c, d))
        assert (z.c, z.d, z.pivots) == (c, d, coeff)
        assert z.residuals == (0,) * 7 and z.output() == p
        assert recover_six(p, free(c, d)[:4] + free(c, d)[5:]) == z
        # None of the seven nonpivot coordinates is silently discarded.
        shift = tuple(Q(j+1, 7) for j in range(7))
        for i, dx in zip(FINAL, shift):
            p[i] += dx
        assert recover(p, free(c, d)).residuals == shift


def expect_guard(check, name):
    try:
        check()
    except GuardZero as exc:
        assert str(exc) == name
    else:
        raise AssertionError(f"expected zero guard {name}")


def test_zero_guards():
    c, d, coeff = witness(0)
    coeff[-1] = Q(0)
    check_prefix(c, d)
    p = forward(c, d, coeff)
    expect_guard(lambda: recover(p, free(c, d)), "a")

    coeff[-1] = Q(2)
    # Force lambda=0 via d3; the prefix remains an actual four-product prefix.
    e, _ = divide_pivots(d, bases(c, d)[1])
    lam = e[3]+(d[10]-2*c[6])*e[5]+(d[9]-2*c[5])*e[6]
    d[3] -= lam
    check_prefix(c, d)
    p = forward(c, d, coeff)
    expect_guard(lambda: recover(p, free(c, d)), "lambda")

    c, d, coeff = witness(1)
    coeff[-1] = 1
    e, _ = divide_pivots(d, bases(c, d)[1])
    d[6] -= e[6]
    p = forward(c, d, coeff)
    assert recover(p, free(c, d)).output() == p
    expect_guard(lambda: recover_six(p, free(c, d)[:4]+free(c, d)[5:]), "t6")

    # Delta=0 is outside the prefix inverse. The test supplies a formal
    # linear-model target here and does not assert its prefix is realizable.
    c, d, coeff = witness(2)
    coeff[-1] = 1
    c[3] -= prefix_guard(c, d)
    d[7] = c[3]+c[6]*d[9]+c[5]*d[10]-2*c[6]*c[5]
    p = forward(c, d, coeff)
    expect_guard(lambda: recover(p, free(c, d)), "delta")


if __name__ == "__main__":
    test_forward_recovery()
    test_zero_guards()
    print("12 double round trips, 12 seven-residual controls, and all four zero guards checked.")
