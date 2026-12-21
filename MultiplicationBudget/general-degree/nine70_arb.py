"""Nine products, degree 70. Arb finite-box check for both real lifts.

Only python-flint and the exact binary center are used. Coefficients
are in ascending order and all 80 coordinates vary independently.
"""

import json
from math import comb
from pathlib import Path

from flint import arb, arb_mat, arb_poly, ctx, fmpq, fmpq_mat, fmpq_poly

if not __debug__:
    raise RuntimeError("enable assertions")
ctx.prec = 260
n = 80
zero = arb_poly()
one = arb_poly([1])


class Jet:
    """A polynomial in X and its nonzero first variations."""

    def __init__(self, y, d=None):
        self.y = y if isinstance(y, arb_poly) else arb_poly([y])
        self.d = d if d is not None else {}

    def __add__(self, b):
        if not isinstance(b, Jet):
            b = Jet(b)
        return Jet(
            self.y + b.y,
            {
                i: self.d.get(i, zero) + b.d.get(i, zero)
                for i in self.d.keys() | b.d.keys()
            },
        )

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.y, {i: -v for i, v in self.d.items()})

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return -self + b

    def __mul__(self, b):
        if not isinstance(b, Jet):
            b = Jet(b)
        return Jet(
            self.y * b.y,
            {
                i: self.d.get(i, zero) * b.y + self.y * b.d.get(i, zero)
                for i in self.d.keys() | b.d.keys()
            },
        )

    __rmul__ = __mul__

    def coeff(self, h):
        return Jet(self.y[h], {i: arb_poly([v[h]]) for i, v in self.d.items()})


def evaluate(vals):
    assert len(vals) == n
    z = [Jet(v, {i: one}) for i, v in enumerate(vals)]

    def form(basis, start):
        return sum(v * z[start + j] for j, v in enumerate(basis))

    X = [Jet(arb_poly([0, 1]) ** i) for i in range(11)]
    t, a, h9, h8 = z[:4]
    S = X[2]
    Q = X[4] + t * X[3]
    R = X[5] + a * X[3]
    H = X[10] + form([X[j] for j in (9, 8, 7, 6, 3)], 2)
    W = [R, Q, S, X[1]]
    V = [H] + W
    low = [X[j] for j in (9, 8, 7, 6, 3)]
    V2 = [H * Q, H * S, H * X[1]] + low
    B = H * H + form(V2, 7)
    D = H * R + form(V2, 15)
    W2 = [D] + V
    W3 = [B] + W2
    A = B + form(W2, 23)
    F = z[29] * D + form(V, 30)
    C = D + form(V, 35)
    J = (1 - z[29]) * H + form(W, 40)
    P = A * C + z[44] * F * J
    E = A * J + F * C
    W4 = [E] + W3
    M = P + form(W4, 45)
    N = E + form(W3, 53)
    Y = M * M - N * N + form([P] + W4 + [X[0]], 60)
    assert Y.y.degree() == 70 and Y.y[70] == 1
    assert all(y.degree() < 70 for y in Y.d.values())
    equations = [Y.coeff(i) for i in range(70)]

    # The repeated products are recovered modulo the OLD space V.
    for j in (70, 75):
        mu = z[j + 4]
        u = Jet(arb((1, -1))) * (
            mu * R + sum((z[7 + i] + mu * z[15 + i]) * w for i, w in enumerate(W[1:]))
        )
        v = form(W, j)
        diff = u * u - v * v - form(low, 10) - mu * form(low, 18)
        for pivot, head in [(10, H), (5, R), (4, Q), (2, S), (1, X[1])]:
            diff = diff - diff.coeff(pivot) * head
        equations.extend(diff.coeff(i) for i in (9, 8, 7, 6, 3))
    residual = arb_mat([[v.y[0]] for v in equations])
    jac = arb_mat([[v.d.get(i, zero)[0] for i in range(n)] for v in equations])
    disc = 4 * t * h9 + 8 * a + h9 * h9 - 4 * h8
    return residual, jac, disc.y[0]


def norm(A):
    return max(
        sum(A[i, j].abs_upper() for j in range(A.ncols())).abs_upper()
        for i in range(A.nrows())
    )


def load_center():
    raw = json.loads(Path(__file__).with_name("nine70_center.json").read_text())
    z = [arb((int(k), -raw["exponent"])) for k in raw["numerators"]]
    assert all(x.is_exact() for x in z)
    return z


def rational_check(y, A):
    # Independent rational interpolation. In particular evaluate the
    # two split equations from the full products rather than low parts.
    raw = json.loads(Path(__file__).with_name("nine70_center.json").read_text())
    z = [fmpq(int(c), 1 << raw["exponent"]) for c in raw["numerators"]]
    X = fmpq_poly([0, 1])
    unit = fmpq_poly([1])

    def value(z):
        def line(L, i):
            return sum(v * z[i + j] for j, v in enumerate(L))

        t, a = z[:2]
        S = X * X
        Q = S * (S + t * X)
        R = (Q + (a + t * t) * S) * X - t * Q
        H = X**10 + z[2] * X**9 + z[3] * X**8 + z[4] * X**7 + z[5] * X**6 + z[6] * X**3
        W = [R, Q, S, X]
        V = [H, R, Q, S, X]
        basis = [H * Q, H * S, H * X, X**9, X**8, X**7, X**6, X**3]
        B = H**2 + line(basis, 7)
        D = H * R + line(basis, 15)
        A = B + line([D] + V, 23)
        F = z[29] * D + line(V, 30)
        C = D + line(V, 35)
        J = (1 - z[29]) * H + line(W, 40)
        # Product of (A+sqrt(theta) F) and (C+sqrt(theta) J)
        # evaluated on 1 and sqrt(theta).
        P = A * C + z[44] * (F * J)
        E = A * J + C * F
        M = P + line([E, B, D] + V, 45)
        N = E + line([B, D] + V, 53)
        Y = (M + N) * (M - N) + line([P, E, B, D] + V + [unit], 60)
        assert P.degree() == 35 and E.degree() == 30 and E[30] == 1
        assert Y.degree() == 70 and Y[70] == 1
        result = [Y[i] for i in range(70)]
        for j in [70, 75]:
            mu = z[j + 4]
            U = (line([Q, S, X], 7) + mu * (R + line([Q, S, X], 15))) / 2
            Z = line([R, Q, S, X], j)
            residual = (H + U + Z) * (H + U - Z) - B - mu * D
            assert residual.degree() <= 10
            for u in V:
                residual -= residual[u.degree()] * u
            result.extend(residual[i] for i in (9, 8, 7, 6, 3))
        return result

    base = value(z)
    assert y.contains(fmpq_mat([[t] for t in base]))
    columns = []
    for j in range(n):
        col = [fmpq(0)] * n
        z0 = z.copy()
        for i in range(1, 17):
            z0[j] = z[j] + i
            c = fmpq((-1) ** (i + 1) * comb(16, i), i)
            v = value(z0)
            col = [k + c * (x - w) for k, x, w in zip(col, v, base)]
        columns.append(col)
    assert A.contains(fmpq_mat(columns).transpose())
    print("Rational check: 80 center coefficients, 6400 Jacobian entries PASS")


def check():
    z = load_center()
    y, A, d = evaluate(z)
    assert d > 14
    rational_check(y, A)
    eye = arb_mat([[int(i == j) for i in range(n)] for j in range(n)])
    assert y.nrows() == n and A.nrows() == n and A.ncols() == n
    L = A.inv().mid()
    assert all(L[i, j].is_exact() for i in range(n) for j in range(n))
    rad = arb((1, -29))
    box = [w + arb(0, rad) for w in z]
    _, J, delta = evaluate(box)
    assert delta > 14 and box[44] > arb(3) / 2
    assert box[74] < -arb(1) / 8 and box[79] > arb(1) / 8
    q = norm(eye - L * J)
    eps = norm(L * y)
    b = norm(L)
    assert q < arb(1) / 2 and eps < arb((1, -35)) and b < 6656
    ratio = q + (eps + b * arb((1, -43))) / rad
    assert ratio < 1
    print("precision", ctx.prec, "bits; box radius 2^-29")
    print("Delta lower bound", delta.lower())
    print("theta lower bound", box[44].lower())
    print("mu1 upper bound", box[74].upper())
    print("mu2 lower bound", box[79].lower())
    print("norm L upper bound", b)
    print("norm L Phi(z0) upper bound", eps)
    print("norm I-L J(box) upper bound", q)
    print("self-map ratio for targets of norm <= 2^-43", ratio)
    print("PASS")


if __name__ == "__main__":
    check()
