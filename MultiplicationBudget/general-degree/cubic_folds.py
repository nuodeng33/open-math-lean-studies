"""Transverse cubic folds for the linked seven- and eight-product charts.

Use python -B cubic_folds.py --joint --fold with python-flint.
The optional --deep flag refines all fold intervals for further checks.
"""

import argparse

from flint import arb, arb_mat, ctx

from seven_cubic_reverse import SEED7, SEED8, evaluate

if not __debug__:
    raise RuntimeError("enable assertions")


def project7(x):
    """Keep Y7 as the first factor and remove the T row from the residual."""
    z, g = x[29], x[41]
    f = x[40] - z * g
    ff, gg = x[24:29], x[30:35]
    low = [x[35 + i] - g * ff[i] - f * gg[i] for i in range(5)]
    # x[50] is the T-coordinate of the eight-product final readout.
    return x[:24] + [z] + ff[::-1] + [f] + gg[::-1] + [g] + low[::-1] + [x[50] - f * g]


def extend8(y):
    """The special extension Y8=T*Y7."""
    z, f, g = y[24], y[30], y[36]
    ff, gg = y[25:30][::-1], y[31:36][::-1]
    low = [y[41 - i] + g * ff[i] + f * gg[i] for i in range(5)]
    zero = arb(0)
    return (
        y[:24]
        + ff
        + [z]
        + gg
        + low
        + [f + z * g, g]
        + [zero] * 8
        + [y[42] + f * g]
        + [zero] * 4
    )


def joint_box(ev, seed, power=70):
    """A small certified box, using the raw unweighted norm."""
    n = len(seed)
    c = [arb(i) / 10**17 for i in seed]
    for _ in range(4):
        r, J = ev(c)
        corr = J.inv() * r
        c = [(v - corr[i, 0]).mid() for i, v in enumerate(c)]
    r, J = ev(c)
    B = J.inv()
    rho = arb(2) ** (-power)
    box = [v + arb(0, rho) for v in c]
    assert box[23] > arb(1) / 8
    assert not (box[15] ** 2 - box[23] * box[19] ** 2).contains(0)
    _, JJ = ev(box)
    I = arb_mat([[int(i == j) for j in range(n)] for i in range(n)])
    err = I - B * JJ
    for i in range(n):
        assert sum(abs(err[i, j]) for j in range(n)) < arb(1) / 2
        assert abs((B * r)[i, 0]) < rho / 2
    return box


def joint():
    ctx.prec = 320
    a = joint_box(evaluate, SEED8)
    b = joint_box(evaluate, SEED7)
    for label, ev, z in [
        ("eight cubic", evaluate, a),
        ("seven cubic", evaluate, b),
        ("eight cubic projected to seven", evaluate, project7(a)),
        ("seven cubic multiplied by T", evaluate, extend8(b)),
    ]:
        det = ev(z)[1].det()
        assert not det.contains(0)
        print(label, "Jacobian determinant", det)


def fold_on_line(ev, base, changes, steps):
    """Both a cubic fold and transversality along a given line.

    Rows are indexed by degree. Drop row 3 and column 23.
    The two maps have degrees at most 11 in parameters.
    """
    from math import comb

    n = len(base)

    def point(t):
        z = base.copy()
        for j in changes:
            z[j] += t
        return z

    def det(t):
        return ev(point(t))[1].det()

    lo, hi = arb(0), arb(1)
    assert det(lo) > 0 and det(hi) < 0
    for _ in range(steps):
        mid = (lo + hi) / 2
        test = det(mid)
        if test > 0:
            lo = mid
        elif test < 0:
            hi = mid
        else:
            raise ArithmeticError("insufficient precision at bisection")
    assert det(lo) > 0 and det(hi) < 0
    t = (lo + hi) / 2 + arb(0, (hi - lo) / 2)
    z = point(t)
    J = ev(z)[1]
    rows = [i for i in range(n) if i != 3]
    cols = [j for j in range(n) if j != 23]
    A = arb_mat([[J[i, j] for j in cols] for i in rows])
    assert not A.det().contains(0)
    B = A.inv()
    v = B * arb_mat([[-J[i, 23]] for i in rows])
    c = arb_mat([[-J[3, j] for j in cols]]) * B
    v = arb_mat([[1 if j == 23 else v[cols.index(j), 0]] for j in range(n)])
    c = arb_mat([[1 if i == 3 else c[0, rows.index(i)] for i in range(n)]])
    direction = arb_mat([[int(i in changes)] for i in range(n)])

    def mixed(d):
        # c J(z+x d) v is polynomial of degree <=10. The paired products
        # simplify symbolically to A of parameter degree <=5 and B of
        # degree <=4. Z has degree <=9, the full output <=11. The exact
        # symmetric degree-ten stencil computes its derivative at zero.
        h = arb(2) ** -10

        def sample(i):
            y = [p + i * h * d[j, 0] for j, p in enumerate(z)]
            return (c * ev(y)[1] * v)[0, 0]

        total = arb(0)
        for i in range(1, 6):
            total += (-1) ** (i + 1) * comb(10, 5 + i) * (sample(i) - sample(-i)) / i
        return total / (h * comb(10, 5))

    bend = mixed(v)
    transverse = mixed(direction)
    print("fold bracket", t, "minor", A.det())
    print("cubic curvature", bend, "transversality", transverse)
    assert not bend.contains(0) and not transverse.contains(0)
    return z


def fold(deep=False):
    ctx.prec = 560 if deep else 320
    y = joint_box(evaluate, SEED7, 360 if deep else 190)
    print("regular seven, critical eight")
    single8 = fold_on_line(evaluate, extend8(y), (42, 43), 200 if deep else 85)

    print("critical seven, regular eight")
    critical7 = fold_on_line(evaluate, y, (33,), 270 if deep else 115)
    plus = extend8(critical7)
    det = evaluate(plus)[1].det()
    print("extended determinant", det)
    assert det > 0

    print("critical seven, critical eight")
    double8 = fold_on_line(evaluate, plus, (42, 43), 180 if deep else 65)
    return {
        "base7": y,
        "single8": single8,
        "fold7": critical7,
        "lift8_from_fold7": plus,
        "double8": double8,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--joint", action="store_true")
    parser.add_argument("--fold", action="store_true")
    parser.add_argument("--deep", action="store_true")
    options = parser.parse_args()
    if options.joint:
        joint()
    if options.fold or options.deep:
        fold(deep=options.deep)
    if not (options.joint or options.fold or options.deep):
        parser.print_help()
