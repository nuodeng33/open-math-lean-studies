"""Ordinary third/fourth products, top slots, and exact coefficient derivative checks."""

from pathlib import Path

from flint import fmpq, fmpq_mpoly_ctx, fmpq_poly

from quartic_power_check import SIXS, SLOTS, Form, W, model


def symbolic(n):
    s = 3 if n == 32 else 4
    ring = fmpq_mpoly_ctx.get(["X", "h", "v", "b", "j", "k", "D2", "D3", "D5", "r"])
    X, h, v, b, j, k, D2, D3, D5, r = ring.gens()
    Z = X**4
    d = (D2 - s * h) / (s - 1)
    e = (D3 - s * v) / (s - 1)
    w = h * v + (D5 + (s - 1) * d * e - D2 * D3) / s
    H = Z**2 + h * X**6 + v * X**5 + w * X**3
    T = (
        Z**3
        + (h + d) * X**10
        + (v + e) * X**9
        + (w + h * e + v * d) * X**7
        + b * X**6
        + j * X**5
        + k * X**3
    )

    def free(P):
        return all(idx[0] in (0, 1, 2, 4) for idx in P.monoms())

    a0, a1 = (h + 1) / 2, (h - 1) / 2
    third = (Z + a0 * X**2 + (a0 * v - w) * X) * (Z + a1 * X**2 + (w - a1 * v) * X)
    assert free(H - third)
    b0 = b - v * e + h * h * d
    j0 = j - w * d + h * d * v
    g = w - h * e - v * d + 2 * d * e
    offset = e * b0 + d * j0 - h * d * w - k
    fourth = (H + r * Z + (b0 + (h - d) * r) * X**2 + (j0 + (v - e) * r) * X) * (
        Z + d * X**2 + e * X
    )
    assert free(fourth - (r + h * d) * H - T - (offset - r * g) * X**3)
    top = (
        H * T ** (s - 1)
        - X**n
        - D2 * X ** (n - 2)
        - D3 * X ** (n - 3)
        - D5 * X ** (n - 5)
    )
    assert all(idx[0] == n - 4 or idx[0] < n - 5 for idx in top.monoms())
    assert g.subs({6: 0, 7: 0, 8: 0}) == (10 if n == 32 else fmpq(77, 9)) * h * v
    print(n, "symbolic third product, fourth pivot and top coefficients checked")


def raw(x):
    # The seven-product split uses an ordered pair represented by its
    # mean and its difference divided by twice sqrt(kappa).
    U = fmpq_poly([0, 1])
    Z = U**4
    h, b, j, k, v = x[:5]
    s = 3 if len(x) == 25 else 4
    H = Z**2 + h * U**6 + v * U**5 + fmpq(2 * s - 1, s - 1) * h * v * U**3
    T = (
        Z**3
        - (h * U**10 + v * U**9 + h * v * U**7) / (s - 1)
        + b * U**6
        + j * U**5
        + k * U**3
    )
    E = [Z, U**2, U, U**0]

    def mix(i, seq):
        return sum((x[i + k] * v for k, v in enumerate(seq)), fmpq_poly())

    if s == 3:
        M = T + mix(6, [H, *E])
        K = H + mix(11, E)
        R = mix(15, [H, *E])
        V = mix(20, E)
        fifth = K * (M - R)
        return (fifth + V) * (M + R) + x[24] * K
    M = T + mix(6, [H, *E[:3]])
    R = H + mix(10, E[:3])
    P = mix(13, [H, *E[:3]])
    Q = mix(17, [H, *E[:3]])
    L0, L1, J0, J1 = M - P, R - Q, M + P, R + Q
    mean = L0 * J0 + x[21] * L1 * J1
    mixed = (L0 * J1 + L1 * J0) / 2
    F = mean + x[22] * mixed + mix(23, [T, H, *E])
    G = mixed + mix(29, [T, H, *E])
    return F * G + x[35] * T + x[36] * H


def check_seed(seed):
    x = [fmpq(a, 2**47) for a in seed]
    y = raw(x)
    n = len(x) + 7
    assert y.degree() == n and y[n] == 1
    assert all(y[i] == 0 for i in (n - 1, n - 2, n - 3, n - 5))
    indices = SIXS if n == 32 else SLOTS
    Form.degree = 0
    Form.certify = True
    z, J = model([Form(a * (W // 2**47)) for a in seed], (0, 0, 0), True, zeta=1)

    def contains(v, u):
        return abs(v.p[0] - W * u) <= v.e

    assert all(contains(v, y[i]) for i, v in zip(indices, z, strict=True))
    for a in range(len(x) - 1):

        def evaluate(d, a=a):
            t = x.copy()
            t[a + (a >= 5)] += d
            return raw(t)

        col = (8 * (evaluate(1) - evaluate(-1)) + evaluate(-2) - evaluate(2)) / 12
        assert all(contains(row[a], col[i]) for i, row in zip(indices, J, strict=True))


def run(n):
    symbolic(n)
    cells = [
        list(map(int, s.split()))
        for s in Path(__file__)
        .with_name(f"ordinary356-{n}.txt")
        .read_text(encoding="ascii")
        .splitlines()
    ]
    count = 0
    for f in (3, 5, 6, -6):
        rows = [r for r in cells if r[0] == f]
        for r in (rows[0], rows[len(rows) // 2], rows[-1]):
            check_seed(r[4:])
            count += 1
    print(
        n,
        count,
        "ordinary centers, all active rows and",
        count * (n - 8),
        "full derivative columns checked",
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    run(32)
    run(44)
    print("PASS")
