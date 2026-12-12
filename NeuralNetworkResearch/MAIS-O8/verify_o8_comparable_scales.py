"""Exact finite checks for COMPARABLE-PAIR-SCALES.md, sections 4 and 5.

These controlled linear updates test the dyadic product algebra at distinct
readout and hidden scales. They need not arise from a logistic trajectory.
No numerical tolerances, infinite-time claims or volume tests are used.
"""
from fractions import Fraction as Q
from itertools import product

from verify_o8_uniform_pair import add, eye, mm, mv, transpose


def step_matrix(p, a, b, d, sign):
    """Attach the switching column, row and scalar to the slow coordinates."""
    return (tuple(row + (sign*x,) for row, x in zip(p, a, strict=True))
            + (tuple(sign*x for x in b) + (d,),))


def check_case(power, coupling_power, sign):
    theta = Q(1, 2**12)
    eta = theta / 2**power
    c = Q(1, 2**coupling_power) if coupling_power else Q(0)
    if c:
        # Coordinates A1, A2, D1, D2. The off-diagonal readout coupling
        # may be much smaller than either theta or eta.
        p = ((1-theta, -sign*c*theta, -eta, 0),
             (-sign*c*theta, 1-theta/2, 0, -eta),
             (-eta, 0, 1, 0),
             (0, -eta, 0, 1))
    else:
        # Coordinates A1, D1, J. The one-way forcing column remains
        # of order theta even when the normal translation is order eta.
        p = ((1-theta, -eta, -sign*theta),
             (-eta, 1, 0),
             (0, 0, 1-theta))
    size = len(p)
    a = b = (-eta/4,) + (Q(0),)*(size-1)
    d = Q(1)
    bound = eta/4
    raw = {s: step_matrix(p, a, b, d, s) for s in (-1, 1)}
    count = 0
    for level in range(7):
        length = 1 << level
        scale = theta*length
        for s in (-1, 1):
            assert raw[s] == step_matrix(p, a, b, d, s)
        assert max(map(abs, a+b)) <= bound
        assert abs(d-1) <= 4*length*eta**2
        if c:
            assert p == transpose(p)
            assert b == tuple((-1)**level*x for x in a)
            assert max(abs(a[1]), abs(a[3]), abs(b[1]), abs(b[3])) <= c*bound
            assert abs(p[0][1] + sign*c*scale) <= 10*c*scale**2
        else:
            assert a[2] == p[2][0] == p[2][1] == 0
            assert p[2][2] == (1-theta)**length
            assert p[0][1] == p[1][0]
            assert b[:2] == tuple((-1)**level*x for x in a[:2])
            assert abs(p[0][2] + sign*scale) <= 10*scale**2
        count += 1

        # Use the full opposite-sign product independently of the block
        # formulas. In the triangular case the transpose in b is essential.
        raw = {s: mm(raw[-s], raw[s]) for s in (-1, 1)}
        diff = add(p, eye(size), -d)
        outer = tuple(tuple(x*y for y in b) for x in a)
        p, a, b, d = (add(mm(p, p), outer, -1),
                      mv(diff, a),
                      tuple(-x for x in mv(transpose(diff), b)),
                      d*d-sum(x*y for x, y in zip(a, b, strict=True)))
        bound *= 8*scale
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    total = sum(check_case(*args) for args in
                product((6, 15, 30), (0, 4, 12, 60), (-1, 1)))
    assert total == 168
    print("Scaled dyadic exact product comparisons:", total)
