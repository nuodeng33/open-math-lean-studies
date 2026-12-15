"""Independent interval tests at one common regular target of A, B and C."""

from itertools import combinations
from pathlib import Path

from flint import arb, arb_mat, arb_poly, ctx, fmpq, fmpq_mat, fmpq_poly

if not __debug__:
    raise RuntimeError("Keep assertions enabled")

ctx.prec = 320
slots = [3, *range(5, 31)]


def formula(key, t, Poly):
    X = Poly([0, 1])
    if key == "A":
        (
            A,
            B,
            chi,
            d,
            f,
            t6,
            t5,
            t3,
            a,
            b,
            om,
            al,
            v8,
            v6,
            v5,
            v4,
            v3,
            v2,
            v1,
            v0,
            q,
            j,
            n4,
            n2,
            n1,
            r12,
            r8,
        ) = t
        D = Poly([0, 0, 0, chi, 0, B, A, 0, 1])
        T = Poly(
            [0, 0, 0, t3, 0, t5, t6, chi + A * f + B * d - 2 * A * B, 0, f, d, 0, 1]
        )
        M = (
            (T + D * om) * Poly([0, b, a, 0, 1])
            + T * al
            + Poly([v0, v1, v2, v3, v4, v5, v6, 0, v8])
        )
        N = T * q + D * j + Poly([0, n1, n2, 0, n4])
        F = M + N
        Y = M * M - N * N + T * r12 + D * r8
        guards = [chi - A * b - B * a + 2 * a * b, b]
        full = [D, T, F, F * X, F * X**2, F * X**4, F * D, F * T]
        low = [
            [0, 1, A, B, chi],
            [1, q * q, -2 * a * q * q, -2 * b * q * q, 6 * a * b * q * q],
        ]
    else:
        (
            A,
            B,
            c4,
            chi,
            c2,
            c1,
            c0,
            d,
            f,
            m8,
            m6,
            m5,
            m4,
            m3,
            m2,
            m1,
            m0,
            q,
            n4,
            n2,
            n1,
            a,
            v4,
            v2,
            v1,
            v0,
            beta,
        ) = t
        D = Poly([c0, c1, c2, chi, c4, B, A, 0, 1])
        M = Poly(
            [
                m0,
                m1,
                m2,
                m3,
                m4,
                m5,
                m6,
                chi + A * f + B * d - 2 * A * B,
                m8,
                f,
                d,
                0,
                1,
            ]
        )
        U = D * q + Poly([0, n1, n2, 0, n4])
        V = Poly([v0, v1, v2, 0, v4])
        F = M + U + (a if key == "B" else 0)
        guards = [B]
        full = [D, F, F * D, F * D * D, F * D * X, F * D * X**2, F * D * X**4]
        low = [[0, 1, A, B, chi]]
        if key == "B":
            Y = D * (M * M - (U + a) ** 2) + F * V + D * beta
            full += [F * X, F * X**2, F * X**4]
        else:
            Y = D * (M * M - U * U + D * a + V) + M * beta
            full += [D * D, D * X, D * X**2, D * X**4]
            L = X**4 + X**2 * (d - A) + X * (f - B)
            R = M - D * L
            R = R - D * R[8]
            low += [[0, 0, R[6], R[5], R[3]]]
    guards += [q, chi - A * (f - B) - B * (d - A) + 2 * (d - A) * (f - B)]
    residual = [Y[i] - int(i == 16) for i in slots]
    return residual, guards, [[v[i] for i in slots] for v in full], low


def linearization(key, v, Poly, Mat):
    def error(i, j):
        y = list(v)
        y[i] += j
        return formula(key, y, Poly)[0]

    # All coordinate degrees are at most six.
    cols = []
    for i in range(27):
        col = [0] * 27
        for j, weight in [(1, 45), (2, -9), (3, 1)]:
            col = [
                x + weight * (a - b) for x, a, b in zip(col, error(i, j), error(i, -j))
            ]
        cols.append(col)
    return Mat(cols).transpose() / 60, Mat([[x] for x in formula(key, v, Poly)[0]])


def box(key, seed):
    v = [fmpq(j, 10**11) for j in seed]
    den = 10**42
    for _ in range(3):
        J, error = linearization(key, v, fmpq_poly, fmpq_mat)
        steps = J.solve(error)
        v = [a - steps[i, 0] for i, a in enumerate(v)]
        v = [fmpq((a.p * den) // a.q, den) for a in v]
    J, residual = linearization(key, v, fmpq_poly, fmpq_mat)
    inverse = J.inv()
    rad = fmpq(1, 10**26)
    assert max(abs(q[0]) for q in (inverse * residual).tolist()) < rad / 10
    points = [arb(x, rad) for x in v]
    Jbox, _ = linearization(key, points, arb_poly, arb_mat)
    product = (arb_mat(inverse) * Jbox).tolist()
    assert max(
        sum(abs(q - int(i == j)) for j, q in enumerate(row))
        for i, row in enumerate(product)
    ) < arb("1e-8")
    _, guards, full, low = formula(key, points, arb_poly)
    assert all(not arb(q).contains(0) for q in guards)
    return full, low


def verify(rows, bound):
    W = arb_mat(rows)
    gram = W * W.transpose()
    determinant = gram.det()
    assert determinant > bound
    return determinant


def main():
    data = {}
    seeds = Path(__file__).resolve().parents[1] / "J15" / "axis-seeds.txt"
    for line in seeds.read_text(encoding="ascii").splitlines():
        key, j, *values = line.split()
        if j == "16":
            data[key] = box(key, list(map(int, values)))
            print(key, "regular box verified")
    assert set(data) == set("ABC")
    lower = {"AB": [171, 11], "AC": [10, 11], "BC": [fmpq(37, 100), 6]}
    for i, j in combinations("ABC", 2):
        for side in [0, 1]:
            rows = data[i][side] + data[j][side]
            print(i + j, len(rows), verify(rows, lower[i + j][side]))


if __name__ == "__main__":
    main()
