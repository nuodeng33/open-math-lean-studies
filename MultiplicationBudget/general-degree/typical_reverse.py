"""Independent Arb check of all six typical-cost centers and their reversals."""

import ast
from fractions import Fraction as Q
from math import comb
from pathlib import Path

from flint import arb, arb_mat, arb_poly, ctx

from seven_cubic_reverse import evaluate as reverse

if not __debug__:
    raise RuntimeError("enable assertions")


def lower(z):
    def X(i):
        return arb_poly([0] * i + [1])

    def combine(a, b):
        return sum((p * c for p, c in zip(a, b, strict=True)), arb_poly())

    V0 = [X(4), X(2), X(1)]
    D = [X(i) for i in (6, 5, 4, 3, 2, 1)]
    L = V0[0] + combine(V0[1:], z[:2])
    H = X(8) + combine(D, z[2:8])
    T = H * L
    V = [H, *V0]
    M = T + combine(V, z[8:12])
    G = H + combine(V0, z[12:15]) + z[19]
    N = combine(V, z[15:19])
    old = [T, *V]
    F = (M + N) * (M - N) + combine(old, z[20:25])
    Y = F * G + combine(old, z[25:30]) + z[30]
    assert Y.degree() == 32 and Y[32].contains(1) and Y[31].contains(0)
    dM = 2 * M * G
    dN = -2 * N * G
    dT = dM + z[20] * G + z[25]
    dH = dT * L + z[8] * dM + z[15] * dN + z[21] * G + z[26] + F
    dL = H * dT
    cols = [dL * p for p in V0[1:]] + [dH * p for p in D]
    cols += [dM * p for p in V] + [F * p for p in V0] + [dN * p for p in V]
    cols += [F] + [G * p for p in old] + old + [X(0)]
    assert len(cols) == 31
    return arb_mat([[Y[i]] for i in range(31)]), arb_mat(
        [[c[i] for c in cols] for i in range(31)]
    )


def compose(f, a, b):
    v = []
    for c in reversed(f):
        v = [c + b * (v[0] if v else 0)] + [
            a * v[i] + b * (v[i + 1] if i + 1 < len(v) else 0) for i in range(len(v))
        ]
    return v


def check(seed, target):
    m = len(seed)
    assert target[-2:] == [0, 1] and m == len(target) - 2
    shift = arb_mat(
        [
            [
                arb(Q(target[i]).numerator) / Q(target[i]).denominator
                - int(i == 3 and m > 31)
            ]
            for i in range(m)
        ]
    )

    def evaluate(z):
        y, J = (lower if m == 31 else reverse)(z)
        return y - shift, J

    point = [arb(k) / 2**54 for k in seed]
    for _ in range(6):
        f, J = evaluate(point)
        d = J.solve(f)
        point = [(a - d[i, 0]).mid() for i, a in enumerate(point)]
    f, J = evaluate(point)
    B = J.inv().mid()
    correction = B * f
    R = arb(2) ** -72
    box = [c + arb(0, R) for c in point]
    if m > 31:
        assert box[23] > arb(1) / 32
    _, DJ = evaluate(box)
    I = arb_mat([[int(i == j) for i in range(m)] for j in range(m)])

    def norm(A):
        return max(
            sum(abs(A[i, j]) for j in range(A.ncols())).upper()
            for i in range(A.nrows())
        )

    a, b, c = norm(B), norm(correction), norm(I - B * DJ)
    assert a < 2**30 and b < arb(2) ** -132 and c < arb(1) / 8
    assert b + c * R + a * arb(2) ** (-103) < R
    print(
        "extent",
        m + 1,
        "norm, error, defect",
        *(float(t) for t in (a, b, c)),
        "spacing",
        float(box[23]) if m > 31 else "n/a",
    )


def main():
    import typical_centers

    source = ast.parse(Path(typical_centers.__file__).read_text(encoding="utf-8-sig"))
    seed = next(
        ast.literal_eval(s.value)
        for s in source.body
        if isinstance(s, ast.Assign) and s.targets[0].id == "SEEDS"
    )
    ctx.prec = 384
    for r, n, s, key1, key2 in [
        (32, 44, Q(2), "32-bin", "44-13"),
        (44, 56, Q(15, 8), "44-bin", "56-13"),
        (32, 56, Q(11, 4), "32-bin24", "56-25"),
    ]:
        k = n - r
        print("pair", r, n)
        f = [comb(n, i) for i in range(n + 1)]
        B = f[k:]
        shift = Q(-n, r)
        centered = [b / s**r for b in compose(B, s, shift)]
        assert centered == typical_centers.centered_quotient(r, n, s)
        uncentered = [b * s**r for b in compose(centered, 1 / s, -shift / s)]
        assert f[:k] + uncentered == f
        check(seed[key1], centered)
        upper = [int(i == n or i == k + 1) for i in range(n + 1)]
        assert upper[k:] == [int(i == 1 or i == r) for i in range(r + 1)]
        check(seed[key2], upper)
    print("PASS: exact quotient and affine reversal, six reverse Jacobians")


if __name__ == "__main__":
    main()
