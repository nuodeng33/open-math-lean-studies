"""Both signs in each of the three lower charts for two fixed high products."""

from pathlib import Path

from beta_surrogates import SEED, X, arb, arb_mat, ctx, data, lin

if not __debug__:
    raise RuntimeError("enable assertions")
I = (3, *range(5, 31))


def times(P, indices):
    return [P * X(j) for j in indices]


def chart(z, tag):
    if tag == "A":
        a, b, w, d, e = z[:5]
        ih, it = [6, 5, 3], [10, 9, 6, 5, 3]
        H = X(8) + lin(z[:3], times(X(0), ih))
        T = X(12) + lin(z[3:8], times(X(0), it))
        idx = (0, 1, 2, 3, 4)
    else:
        a, b, w, d, e = (z[j] for j in (0, 1, 3, 7, 8))
        ih, it = [6, 5, 4, 3, 2, 1, 0], [10, 9, 8, 6, 5, 4, 3, 2, 1, 0]
        H = X(8) + lin(z[:7], times(X(0), ih))
        T = X(12) + lin(z[7:17], times(X(0), it))
        idx = (0, 1, 3, 7, 8)
    T += X(7) * (w + a * e + b * d - 2 * a * b)
    guard = lambda x, y: w - a * y - b * x + 2 * x * y
    eta = w - a * b / 2
    tests = [b, guard(d - a, e - b)]
    if tag == "A":
        L = X(4) + z[8] * X(2) + z[9] * X(1)
        low8 = [8, 6, 5, 4, 3, 2, 1, 0]
        M = (T + z[10] * H) * L + z[11] * T + lin(z[12:20], times(X(0), low8))
        N = z[20] * T + z[21] * H + lin(z[22:25], times(X(0), [4, 2, 1]))
        Y = M**2 - N**2 + z[25] * T + z[26] * H
        dT = 2 * M * (L + z[11]) - 2 * z[20] * N + z[25]
        dH = 2 * M * L * z[10] - 2 * z[21] * N + z[26]
        J = times(dH, ih) + times(dT, it) + times(2 * M * (T + z[10] * H), [2, 1])
        J += [2 * M * H * L, 2 * M * T] + times(2 * M, low8) + [-2 * N * T, -2 * N * H]
        J += times(-2 * N, [4, 2, 1]) + [T, H]
        tests.extend([z[9], z[20], guard(z[8], z[9])])
    else:
        U = z[17] * H + lin(z[18:21], times(X(0), [4, 2, 1]))
        V = lin(z[22:26], times(X(0), [4, 2, 1, 0]))
        if tag == "B":
            U += z[21]
            G = T**2 - U**2 + z[26]
            Y = H * G + (T + U) * V
            dH = G
            dT = 2 * H * T + V
            dU = V - 2 * H * U
            end = times(dU, [4, 2, 1, 0]) + times(T + U, [4, 2, 1, 0]) + [H]
        else:
            assert tag == "C"
            G = T**2 - U**2 + z[21] * H + V
            Y = H * G + z[26] * T
            dH = G + z[21] * H
            dT = 2 * H * T + z[26]
            dU = -2 * H * U
            end = times(dU, [4, 2, 1]) + [H**2] + times(H, [4, 2, 1, 0]) + [T]
        J = times(dH + z[17] * dU, ih) + times(dT, it) + [dU * H] + end
        tests.append(z[17])
    for k, v in zip(idx, [e - 2 * b, d - 2 * a, arb(1), b, a], strict=True):
        J[k] += v * dT * X(7)
    assert len(J) == 27 and Y.degree() == 32 and Y[32] == 1 and Y[31] == 0
    return (
        arb_mat([[Y[i]] for i in I]),
        arb_mat([[p[i] for p in J] for i in I]),
        eta,
        tests,
    )


def check(Y, tag, sg, seed):
    assert len(seed) == 27
    z = [arb(s) / 10**14 for s in seed]
    for _ in range(6):
        f, J, _, _ = chart(z, tag)
        u = J.solve(f - Y.mid())
        z = [(a - u[j, 0]).mid() for j, a in enumerate(z)]
    f, J, _, _ = chart(z, tag)
    B = J.inv().mid()
    box = [a + arb(0, arb(2) ** -44) for a in z]
    _, JJ, eta, guards = chart(box, tag)
    R = arb_mat([[int(i == j) for i in range(27)] for j in range(27)]) - B * JJ
    u = B * (f - Y)
    for j in range(27):
        assert sum(abs(B[j, k]) for k in range(27)) < 2**24
        assert sum(abs(R[j, k]) for k in range(27)) < arb("0.25")
        assert abs(u[j, 0]) < arb(2) ** -48
    assert sg * eta > arb("0.02")
    assert all(not v.contains(0) for v in guards)
    print(tag, sg, eta.str(12))


def main():
    ctx.prec = 320
    x = [arb(v) / 10**14 for v in SEED]
    for _ in range(7):
        *_, f, J = data(x)
        w = J.solve(f)
        x = [(u - w[i, 0]).mid() for i, u in enumerate(x)]
    box = [t + arb(0, arb(2) ** -90) for t in x]
    H, _L, T, F, G, _, _ = data(box, arb(0, arb(2) ** -125))
    target = [arb_mat([[Z[i]] for i in I]) for Z in (H * F, T * G)]
    got = set()
    for line in (
        Path(__file__)
        .with_name("beta-scalars.txt")
        .read_text(encoding="ascii")
        .splitlines()
    ):
        j, tag, sg, *seed = line.split()
        j, sg = int(j), int(sg)
        print(j, end=" ")
        check(target[j], tag, sg, [int(z) for z in seed])
        got.add((j, tag, sg))
    assert got == {(j, k, s) for j in [0, 1] for k in "ABC" for s in (-1, 1)}
    print(
        "12 lower branches; radius 2^-44, inverse below 2^24, defect below 1/4, central correction below 2^-48. PASS"
    )


if __name__ == "__main__":
    main()
