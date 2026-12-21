"""Two open guards for every point of the verified weak monomial box.

The companion script polar_cubic.py checks the universal identities.
This script uses python-flint and the existing weak monomial certificate.
"""

from flint import arb, arb_mat, arb_poly

from one_direction import X, data, form, main


def marks(z):
    H, L, T, _U, V, _, _left, _right, A, _C, G, _F, _Y = data(z)
    x, S = X(1), X(2)
    d, e = L[2], L[1]
    u, v = H[6] - 2 * d, H[5] - 2 * e
    h = H[3] - H[6] * e - H[5] * d + 2 * d * e
    tail = [H * H, H * S, H * x, L * S, L * x, x * S]
    early = [H, L, S, x]
    base = [*V, T * T, *[T * r for r in early], *tail]
    rows = [*range(7), *range(8, 15), 16, 20, 24]
    projector = arb_mat([[v[j] for v in base] for j in rows]).inv()

    def project(v):
        return (projector * arb_mat([[v[j]] for j in rows])).entries()

    a0, a1 = project(A), project(G)
    L0, L1 = form(a0[7:11], early), form(a1[7:11], early)
    g0, g1, g2 = [project(v)[11:] for v in [L0 * L0, L0 * L1 * 2, L1 * L1]]
    p, a, b, c, d1, e1 = [
        arb_poly([r - 4 * m, s - 4 * n, t])
        for r, s, t, m, n in zip(g0, g1, g2, a0[11:], a1[11:], strict=True)
    ]
    f = a1[8]
    eta = ((a[2] * b[1] + a[1] * b[2] - a[2] * b[2] * p[1]) / 2 - e1[1]) / h
    j, k = c[1] + u * eta, d1[1] + v * eta
    det = a[2] * b[1] - a[1] * b[2]
    lm = (a[2] * k - b[2] * j) / det
    be = (j * b[1] - k * a[1]) / det
    center = (p[1] * lm**2 + 2 * lm * be - eta) / (2 * (f - lm) ** 2)
    A = (lm - f) * (a[2] - (lm + f) * u)
    B = (lm - f) * (b[2] - (lm + f) * v)
    Z = -h * (lm - f) * (lm + f)
    print(
        "guards",
        det.str(8),
        (lm - f).str(8),
        "eta",
        eta.str(8),
        "midpoint",
        center.str(10),
    )
    print("escape", *(x.str(8) for x in (A, B, Z)))
    assert arb("-0.006") < det < arb("-0.004")
    assert arb("-0.11") < lm - f < arb("-0.10")
    assert not A.contains(0) and not B.contains(0) and not Z.contains(0)
    print("Separated positions and unbounded correction guards. PASS")


if __name__ == "__main__":
    _, box, *_ = main()
    marks(box)
