"""Jacobian comparison of B 11-row reduction, J44BA conventions."""

import runpy
from pathlib import Path

ba = runpy.run_path(
    Path(__file__).resolve().parents[1] / "J44BA" / "verify-beta-flow.py"
)
X, D, Q, upper, res, v0, beta_chart, jac, order, seed = (
    ba[name]
    for name in (
        "X",
        "D",
        "Q",
        "upper",
        "res",
        "v0",
        "beta_chart",
        "jac",
        "order",
        "seed",
    )
)


def rows(Y, v):
    A, B, u, x, y, V1, V2, w, t, sigma, zeta = v
    k, ell, chi, H, L, h, a, _K0 = upper(Y, A, B)
    U = X**4 + (A - k) * X**2 + (B - ell) * X
    dH = u * U + x * X**2 + y * X
    alpha = sigma / h
    J = L + a - alpha / 2
    P = (H + dH) * J + V1 * X**2 + V2 * X + w * J + t
    D0 = H - 2 * dH
    G = Y // P - D0 * P - alpha * D0**2
    G1 = G - G[12] * P
    G2 = G1 - D0 * (G1[10] * X**2 + G1[9] * X)
    W = G2 + zeta * (P - D0 * L)
    r6 = W[6] - A * W[8]
    r5 = W[5] - B * W[8]
    r3 = W[3] - chi * W[8]
    return [r3 - ell * r6 - k * r5, r5, r6, -G2[7]] + [
        res(Y * U0, P) for U0 in (J * U, J * X**2, J * X, X**2, X, J, X**0)
    ]


def old(y0):
    old = v0(y0)
    (
        k,
        ell,
        _chi,
        H4,
        H2,
        H1,
        aB,
        C,
        _E2,
        _E1,
        _P8,
        F,
        G,
        _P4,
        j,
        _P2,
        _P1,
        _P0,
        _R8,
        _R4,
        _R2,
        _R1,
        _R0,
        A,
        B,
        alpha,
        xi,
        eta,
        s,
        d,
        beta,
    ) = old
    Y = beta_chart(old, False)
    k, ell, _chi, H, L, h, a, _K0 = upper(Y, A, B)
    U = X**4 + (A - k) * X**2 + (B - ell) * X
    x, y = F / 3, G / 3
    u = (ell * F + k * G - j) / (3 * h)
    assert aB == a + 3 * u
    dH = u * U + x * X**2 + y * X
    D0 = H - 2 * dH
    assert (D0[4], D0[2], D0[1]) == (H4, H2, H1)
    J = L + a - alpha / 2
    Jb = L + aB - alpha / 2
    P = D0 * Jb + s * Jb + xi * X**2 + eta * X + d + F * X**6 + G * X**5 + j * X**3
    W = P - (H + dH) * J
    w = W[4]
    W -= w * J
    V1, V2, t = W[2], W[1], W[0]
    assert W == V1 * X**2 + V2 * X + t
    G0 = Y // P - D0 * P - alpha * D0**2
    zeta = G0[12] - C + beta
    r0 = [A, B, u, x, y, V1, V2, w, t, h * alpha, zeta]
    assert not any(rows(Y, r0))
    det11 = jac(lambda r: rows(Y, r), [q.x for q in r0])

    def map31(y):
        out = beta_chart(y, False)
        return [out[j] for j in order]

    det31 = jac(map31, y0)
    print(h.x, det31 / det11)
    assert det31 == -24 * h.x * det11


if __name__ == "__main__":
    for i in range(4):
        old(seed(i) + [i + 3])
