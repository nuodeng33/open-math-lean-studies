"""Two genuine root ends on the entire weak monomial certificate.

This also replays the one-direction program and the guard for preserving G.
"""

from flint import arb, arb_mat, arb_poly
from sympy import Matrix, expand, symbols

from parallel_repair import marks as old_checks

if not __debug__:
    raise RuntimeError("enable assertions")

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
    p, a, b, _c, _d1, _e1 = [
        arb_poly([r - 4 * m, s - 4 * n, t])
        for r, s, t, m, n in zip(g0, g1, g2, a0[11:], a1[11:], strict=True)
    ]
    f = a1[8]

    q2, q3 = a[2] / 2, b[2] / 2
    D1, D2 = u / h, v / h
    disc = p[1] ** 2 - 4 * p[0]
    assert disc > arb("0.016") and disc < arb("0.017")
    assert abs(u * q3 - v * q2) > arb("0.0001")
    xs = []
    for s in [-1, 1]:
        root = (-p[1] + s * (p[1] ** 2 - 4 * p[0]).sqrt()) / 2
        i, j = a(root) / 2, b(root) / 2
        k = i * q3 - j * q2
        w = i * j
        al = -w * (i * D2 - j * D1) / k
        nu = -w * (q2 * D2 - q3 * D1) / k
        j0 = w - h * nu**2 / 2 + h * f * al
        for term in [root, i, j, k, w, al, nu, j0]:
            assert not term.contains(0)
        assert s * al > 0 > s * j0
        lo, hi = ("0.23", "0.25") if s < 0 else ("0.36", "0.38")
        assert arb(lo) < root < arb(hi)
        rho = f - j0 / (h * al)
        xs.append(rho)
        print([t.str(8) for t in [root, i, j, k, w, al, nu, j0, rho]])
    assert xs[0] - xs[1] > arb("0.013")
    print("Both real ends and distinct directions verified.", xs[0] - xs[1])


_, box, *_ = main()
old_checks(box)
marks(box)

# A separate rank test for the first polynomial in the weak incidence.
X0 = symbols("x")
H = X0**8 + X0**6 + X0**5 + 2 * X0**4 + 3 * X0**3 + X0**2 + X0
L = X0**4 + 2 * X0**2 + 5 * X0
R = X0**6 + X0**5 + X0**4 + X0**3 + 2 * X0**2 + X0
lin = [X0**i for i in range(7)] + [H * X0**i for i in range(7)] + [H**2, H**2 * L]
dH = 2 * H * (L**2 + L + 1) + R
dL = H**2 * (2 * L + 1)
cols = lin + [dH * X0**j for j in range(1, 7)] + [dL * X0]
det = Matrix([[expand(p).coeff(X0, i) for p in cols] for i in range(23)]).det()
assert det == -4032
print("Weak degree-24 factor projection under prefix variation, exact minor", det)
