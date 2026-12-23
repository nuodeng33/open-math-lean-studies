"""Pure powers. Physical identities and the explicit uniform neighborhood."""

import argparse
from pathlib import Path

from flint import fmpq, fmpq_mpoly_ctx, fmpq_poly

from pure_check import GRID, SEED, arguments, partition
from quartic_power_check import D0, FACES, SIXS, SLOTS, Form, Poly, Radius, W, model


def symbolic(n):
    s = 3 if n == 32 else 4
    ring = fmpq_mpoly_ctx.get(
        ["U", "h", "v", "b", "j", "k", "D2", "D3", "D5", "r", "A", "B", "C"]
    )
    U, h, v, b, j, k, D2, D3, D5, r, A, B, C = ring.gens()
    Z = U**4 - A * U**2 - B * U - C
    d = (D2 - s * h) / (s - 1)
    e = (D3 - s * v) / (s - 1)
    w = h * v + (D5 + (s - 1) * d * e - D2 * D3) / s
    H = Z**2 + (h * U**2 + v * U) * Z + w * U**3
    T = (
        Z**3
        + ((h + d) * U**2 + (v + e) * U) * Z**2
        + ((w + h * e + v * d) * U**3 + b * U**2 + j * U) * Z
        + k * U**3
    )

    def free(X):
        return all(idx[0] in (0, 1, 2, 4) for idx in X.monoms())

    a0, a1 = (h + 1) / 2, (h - 1) / 2
    third = (Z + a0 * U**2 + (a0 * v - w) * U) * (Z + a1 * U**2 + (w - a1 * v) * U)
    assert free(H - third)
    b0 = b - h * d * A - v * e + h * h * d
    j0 = j - h * d * B - w * d + h * d * v
    g = w - h * e - v * d + 2 * d * e
    num = w * d * A + e * b0 + d * j0 - h * d * w - k
    fourth = (H + r * Z + (b0 + (h - d) * r) * U**2 + (j0 + (v - e) * r) * U) * (
        Z + d * U**2 + e * U
    )
    assert free(fourth - (r + h * d) * H - T - (num - r * g) * U**3)
    assert g.subs({6: 0, 7: 0}) == (10 if n == 32 else fmpq(77, 9)) * h * v + D5 / s
    assert w.subs({6: 0, 7: 0}) == (2 * s - 1) * h * v / (s - 1) + D5 / s
    assert (w + h * e + v * d).subs({6: 0, 7: 0}) == -h * v / (s - 1) + D5 / s
    # Work formally in Z for the top coefficients. Only D_2,D_3,D_5
    # are requested. A drop of four cannot contribute to drop five.
    assert s * h + (s - 1) * d == D2 and s * v + (s - 1) * e == D3
    drop5 = (
        w
        + (s - 1) * (w + h * e + v * d)
        + (s - 1) * (h * (v + e) + v * (h + d))
        + (s - 1) * (s - 2) * (h + d) * (v + e)
    )
    assert drop5 == D5
    print(n, "symbolic physical prefix and arbitrary three upper entries checked")


def direct(x, abc):
    A, B, C = abc
    U = fmpq_poly([0, 1])
    Z = U**4 - A * U**2 - B * U - C
    h, b, j, k, v = x[:5]
    s = 3 if len(x) == 25 else 4
    H = Z**2 + (h * U**2 + v * U) * Z + fmpq(2 * s - 1, s - 1) * h * v * U**3
    T = (
        Z**3
        - (h * U**2 + v * U) * Z**2 / (s - 1)
        + (-h * v * U**3 / (s - 1) + b * U**2 + j * U) * Z
        + k * U**3
    )
    E = [Z, U**2, U, U**0]

    def mix(i, seq):
        return sum((x[i + k] * y for k, y in enumerate(seq)), fmpq_poly())

    if s == 3:
        M = T + mix(6, [H, *E])
        K = H + mix(11, E)
        R = mix(15, [H, *E])
        V = mix(20, E)
        Y = (K * (M - R) + V) * (M + R) + x[24] * K
    else:
        M = T + mix(6, [H, *E[:3]])
        R = H + mix(10, E[:3])
        P = mix(13, [H, *E[:3]])
        Q = mix(17, [H, *E[:3]])
        L0, L1, J0, J1 = M - P, R - Q, M + P, R + Q
        mean = L0 * J0 + x[21] * L1 * J1
        mixed = (L0 * J1 + L1 * J0) / 2
        F = mean + x[22] * mixed + mix(23, [T, H, *E])
        G = mixed + mix(29, [T, H, *E])
        Y = F * G + x[35] * T + x[36] * H
    n = len(x) + 7
    assert Y.degree() == n
    coeffs = []
    while Y:
        Y, r = divmod(Y, Z)
        coeffs.extend(r[i] for i in range(4))
    assert coeffs[n] == 1 and all(coeffs[i] == 0 for i in (n - 1, n - 2, n - 3, n - 5))
    return coeffs


def check_coordinates(rows):
    def verify(row):
        face, i, j, size, scale, *seed = row
        s = fmpq(scale, 16)
        fixed, sg = FACES[face]
        x, abc = arguments(row)
        assert all(
            u.p == Poly([int(v * (W // SEED))]) for u, v in zip(x, seed, strict=True)
        )
        origins = iter([(i, D0), (j, D0 + 1)])
        for d, u in enumerate(abc, 2):
            factor = W * s**d
            if d - 2 == fixed:
                assert factor.denominator == 1 and u.p == Poly([sg * factor.numerator])
                continue
            origin, slot = next(origins)
            v = factor / (2 * GRID)
            assert v.denominator == 1
            p = Poly([(2 * origin + size) * v.numerator])
            p[slot] = size * v.numerator
            assert p == u.p

    for row in rows:
        verify(row)
    for m in range(8, 65):
        for i in range(5):
            verify([i, 503, 304, 123, m, *([0] * 37)])
    print(
        "exact coordinate inputs checked for",
        len(rows),
        "rows, and scales 8 through 64 on all faces",
    )


def original(row):
    k, i, j, size, scale, *data = row
    s = fmpq(scale, 16)
    x = [fmpq(v, SEED) for v in data]
    a = (2 * i + size) * fmpq(1, 2 * GRID)
    b = (2 * j + size) * fmpq(1, 2 * GRID)
    fixed, sg = FACES[k]
    corners = [a, b]
    corners.insert(fixed, fmpq(sg))
    abc = [v * s ** (i + 2) for i, v in enumerate(corners)]
    args, table = arguments(row)
    axes = iter([D0, D0 + 1])
    for i, u in enumerate(table):
        assert u.p[0] == W * abc[i]
        if i != fixed:
            assert u.p[next(axes)] == W * s ** (i + 2) * fmpq(size, 2 * GRID)
    slots = SIXS if len(x) == 25 else SLOTS
    Form.degree = 0
    Form.certify = True
    y, J = model(args, [Form(v.p[0]) for v in table], True, zeta=1)

    def contains(v, r):
        return abs(v.p[0] - W * r) <= v.e

    v = direct(x, abc)
    assert all(contains(u, v[i]) for i, u in zip(slots, y, strict=True))
    for a in range(len(x) - 1):

        def perturb(d, a=a):
            z = x.copy()
            z[a + (a >= 5)] += d
            return direct(z, abc)

        p1, m1, p2, m2 = map(perturb, (1, -1, 2, -2))
        for i, r in zip(slots, J, strict=True):
            q = (8 * (p1[i] - m1[i]) + m2[i] - p2[i]) / 12
            assert contains(r[a], q)


def guardroom(n):
    # Positive nonlinear enclosure on the smallest nonzero grid box.
    x = [Radius(0, int(i != 5)) for i in range(n - 7)]
    y = model(x, [Radius(0)] * 3, zeta=1)
    assert len(y) == n - 8 and min(v.c for v in y) >= 1
    assert W == 2**128
    assert W // 10**22 >= 2**54
    assert (10**9 - 1) * (1 + fmpq(1, 2**33) + fmpq(1, 2**56)) < 10**9
    assert 8 * fmpq(1, 10**18) > fmpq(1, 2**184)
    assert (1 + fmpq(1, 2**36)) ** 4 - 1 < fmpq(1, 2**33)
    assert 1 + 4 * 3**2 + 8 * 3 + 16 < 3**4
    eps = fmpq(1, 2**256)
    k = n // 4
    assert eps * 3**n * fmpq(9, 4) + (1 + 162 * eps / k) ** k - 1 <= fmpq(1, 2**184)
    print(n, "all active nonlinear bounds positive, numerical constants checked")


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("n", type=int, choices=(32, 44))
    parser.add_argument("--data", type=Path)
    args = parser.parse_args()
    n = args.n
    root = args.data or Path(__file__).resolve().parent
    rows = [
        list(map(int, t.split()))
        for t in (root / f"pure-center{n}.txt").read_text(encoding="ascii").splitlines()
    ]
    partition(rows, n)
    check_coordinates(rows)
    symbolic(n)
    if n == 32:
        guardroom(n)
    count = 0
    for face, scale in sorted({(r[0], r[4]) for r in rows}):
        z = [r for r in rows if (r[0], r[4]) == (face, scale)]
        for r in (z[0], z[len(z) // 2], z[-1]):
            original(r)
            count += 1
    print(
        n,
        count,
        "rational centers checked in the ordinary variable, including",
        count * (n - 8),
        "derivative columns",
    )
    print("PASS")


if __name__ == "__main__":
    main()
