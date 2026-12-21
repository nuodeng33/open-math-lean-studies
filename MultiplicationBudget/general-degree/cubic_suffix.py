"""Exclude every last pair or last gate on the two alternative six-gate spaces."""

from flint import arb, arb_mat

from cubic_folds import fold
from cubic_other import REAL7, REAL8
from seven_cubic_reverse import evaluate

if not __debug__:
    raise RuntimeError("enable assertions")


def inverse_box(source, seed):
    # Repeat the cubic_other.py contraction with all target errors included.
    n = len(seed)
    target, _ = evaluate(source)
    center = [(arb(x) / 10**17).mid() for x in seed]
    for _ in range(4):
        output, jac = evaluate(center)
        step = jac.solve(output - target)
        center = [(x - step[i, 0]).mid() for i, x in enumerate(center)]
    output, jac = evaluate(center)
    B = jac.inv().mid()
    rho = arb(2) ** -65
    box = [v + arb(0, rho) for v in center]
    assert box[23] > arb(1) / 64
    residual = B * (output - target)
    identity = arb_mat([[int(i == j) for j in range(n)] for i in range(n)])
    diff = identity - B * evaluate(box)[1]
    for i in range(n):
        assert sum(abs(B[i, j]) for j in range(n)) < 2**28
        assert abs(residual[i, 0]) < arb(2) ** -110
        assert sum(abs(diff[i, j]) for j in range(n)) < arb(1) / 4
    assert arb(2) ** -110 + arb(2) ** -66 + rho / 4 < rho
    return box


def bracket(source):
    # evaluate subtracts a cubic, which does not enter these high slots.
    output, _ = evaluate(source)
    n = len(source) + 1
    a, b, c = [output[n - j, 0] + arb(0, arb(2) ** -94) for j in (2, 3, 5)]
    return a, b, c - a * b


def main():
    corners = fold(deep=True)
    p, q = corners["fold7"], corners["double8"]
    seven, eight = inverse_box(p, REAL7), inverse_box(q, REAL8)
    P, Q = bracket(p), bracket(q)
    a, b, c = [x - y for x, y in zip(Q, P, strict=True)]
    d, e, h = seven[:3]
    checks = [
        ("common bracket", a - h - d),
        ("20+8", a - 2 * h + d),
        ("24+4", 2 * c + a * b - b * d - a * e + 3 * d * e),
        ("reverse 24+20", P[0] - 4 * eight[2] - 3 * eight[0]),
    ]
    for label, value in checks:
        print(label, value.mid().str(10), "radius below 2^-50")
        assert value.rad() < arb(2) ** -50
        assert abs(value) > arb(1) / 10
    print("PASS: both full suffix exclusions, target radius 2^-94")


if __name__ == "__main__":
    main()
