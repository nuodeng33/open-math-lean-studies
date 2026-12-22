"""Exact ordinary-variable product recovery for the 44th-degree quartic chart."""

import json
from pathlib import Path

from flint import fmpq as Q
from flint import fmpq_poly as Poly


def physical(x, U, t):
    k, h, j, n, i, v, g, L, a, r, s = x[:11]
    H = t * t + k * U * t + n * U**2 * t + g * U**3
    T = (
        t**3
        + h * U * t**2
        + j * U * t
        + i * U**2 * t**2
        + v * U**2 * t
        + (g + n * h + k * i - 2 * k * n) * U**3 * t
        + L * U**3
    )
    beta = (n - 1) / 2
    alpha = g - beta * k
    prod = (t + alpha * U + beta * U**2) * (t + (k - alpha) * U + (n - beta) * U**2)
    free = lambda p: all(
        not p[j] for j in range(p.degree() + 1) if j not in [0, 1, 2, 4]
    )
    assert free(H - prod)
    q0 = h - k
    q1 = i - n
    J = t + q0 * U + q1 * U**2
    B = T - H * J
    C = B - B[8] * H
    d1, d2 = C[5], C[6]
    d3 = (C - d1 * U * t - d2 * U**2 * t)[3]
    guard = g - n * q0 - k * q1 + 2 * q0 * q1
    assert guard
    f0 = (q1 * d1 + q0 * d2 - d3) / guard
    f1 = d1 - (q0 - k) * f0
    f2 = d2 - (q1 - n) * f0
    assert free((H + f0 * t + f1 * U + f2 * U**2) * J - (f0 - B[8]) * H - T)

    def pair(co):
        u, P, B, y, M1, K1, M2, K2, x3, x2, x1, x0, y1, y2 = co
        delta = u * u - 4 * P
        assert delta > 0
        G = 2 * T + u * H + B * t + M1 * U + M2 * U**2
        D = H + y * t + K1 * U + K2 * U**2
        # Compute the product of two conjugate linear combinations in the real split.
        S = (G**2 - delta * (D**2)) * Q(1, 4)
        # Separately expand by symmetric and crossed moments.
        Z = B * t + M1 * U + M2 * U**2
        V = y * t + K1 * U + K2 * U**2
        Sdirect = (
            T * T
            + u * H * T
            + P * H * H
            + Z * T
            + (u * Z - delta * V) * H * Q(1, 2)
            + (Z**2 - delta * V**2) * Q(1, 4)
        )
        assert S == Sdirect
        return S + x3 * T + x2 * H + x1 * t + x0 + y1 * U + y2 * U**2

    b1, b2 = pair(x[11:25]), pair(x[25:])
    G = (b1 - b2) * (1 / (x[11] - x[25]))
    F = b1 - (a + x[11]) * G
    Y = F * G + r * T + s * H
    assert F.degree() == 24 and G.degree() == 20
    assert F[24] == G[20] == Y[44] == 1 and not Y[43]
    return Y


def run():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    dirname = Path(__file__).parent
    axes = json.loads((dirname / "quartic-axis44.json").read_text(encoding="ascii"))
    boxes = json.loads((dirname / "quartic-pair44.json").read_text(encoding="ascii"))
    allx = [row[2:] for row in axes] + [row[-1] for row in boxes]
    U = Poly([0, 1])
    for index, x in enumerate(allx):
        qx = [Q(int(i), 10**14) for i in x]
        for c0, c1, c2 in [
            (0, 0, 0),
            (Q(index - 3, 17), Q(index + 4, 11), Q(2 - index, 15)),
        ]:
            t = U**4 + c2 * U**2 + c1 * U + c0
            physical(qx, U, t)
    print(2 * len(allx), "exact checks in ordinary polynomial coordinates passed.")


if __name__ == "__main__":
    run()
