"""One history-48 prefix, two simultaneous escaping half-differences.
Run with python-flint and assertions enabled.
"""

import json
from pathlib import Path

from flint import arb, arb_mat, ctx

if not __debug__:
    raise RuntimeError("enable assertions")

ctx.prec = 320


class D:
    def __init__(self, val, dx=0):
        self.v = arb(val)
        self.d = arb(dx)

    def __add__(self, y):
        if not isinstance(y, D):
            y = D(y)
        return D(self.v + y.v, self.d + y.d)

    __radd__ = __add__

    def __neg__(self):
        return D(-self.v, -self.d)

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        if not isinstance(y, D):
            y = D(y)
        return D(self.v * y.v, self.d * y.v + self.v * y.d)

    __rmul__ = __mul__

    def inv(self):
        t = 1 / self.v
        return D(t, -t * t * self.d)

    def __truediv__(self, y):
        return self * (y if isinstance(y, D) else D(y)).inv()

    def __rtruediv__(self, y):
        return y * self.inv()


def quotient(r, a, b, c):
    # r entries from y^14 downward, quotient through y^1
    z = []
    for j in range(10):
        z.append(
            r[j] - sum(v * z[j - i] for i, v in enumerate([1, a, b, c], 1) if i <= j)
        )
    return z


def square(x, v, j, p, o, rho, alpha, beta):
    # y coefficient 1, and variable y^3,y^4 coefficients v,j.
    # Row six fixes l. Row eight fixes k. Check by direct convolution.
    l = p * (j + x * v) - v * v / 2 - x * j
    b7 = v * j + (x + p) * l - 2 * o * (j + x * v)
    k = alpha * b7 - j * j / 2 - (v + p * x + 2 * o) * l + o * (j + x * v)
    poly = [
        D(0),
        D(1),
        x,
        v,
        j,
        l,
        p * l,
        k + 2 * o * l,
        alpha * k + o * l,
        beta * k,
        -beta * k,
    ]
    rows = [
        sum(
            (poly[i] * poly[m - i] for i in range(max(0, m - 10), min(m, 10) + 1)), D(0)
        )
        for m in range(13)
    ]
    b5 = rows[5]
    rows[4] -= rows[3] - rho * b5
    rows[6] -= p * b5
    rows[7] -= 2 * o * b5
    rows[8] -= o * b5 + alpha * rows[7]
    rows[9] -= beta * rows[7]
    rows[10] += beta * rows[7]
    return [j - v + rho * l, rows[4] / 2, rows[9] / 2, rows[10] / 2], rows


def equations(values, check=False):
    p, o, rho, a = values[:4]
    gamma, delta, z = p / o, 1 / o, (6 - rho) / (1 + 2 * p)
    A, B = gamma - 6 + z, delta - 3 * gamma + 2 * z
    alpha, beta = A / B, -1 / B
    b = 2 * a - 1 - B - 2 * (1 - a - A)
    c = a * a - 3 * a + 2 * b + 1 - gamma * (1 - a - A)
    Z = quotient([D(1)] + [D(0)] * 9, a, b, c)
    eq = [Z[2] - o * Z[5] - A, Z[6] - Z[7] + rho * Z[5]]
    if check:
        assert all(0 in expr.v for expr in [Z[3] - 2 * o * Z[5] - B, Z[4] - p * Z[5]])
        # Exact derivative in n of the last remainder equation S4-S3.
        cneg = [D(0)] * 6 + [D(-1), D(-2), -gamma, -delta, -rho * delta]
        d = quotient(cneg, a, b, c) + [D(0)]
        dn = rho * delta - sum(
            w * (d[6 + i] - d[7 + i]) for i, w in enumerate([c, b, a, 1])
        )
        for y in [o, rho, 1 + 2 * p, B, dn]:
            assert abs(y.v) > arb(2) ** -30
    q11 = []
    rays = [alpha.v]
    for i in (4, 7):
        f, R = square(*values[i : i + 3], p, o, rho, alpha, beta)
        eq += f
        if check:
            assert all(0 in R[k].v for k in (4, 6, 8, 9, 10))
            assert abs(R[11].v) > arb(2) ** -30
        q11.append(R[11].v)
        rays.append((R[12] / R[11]).v)
    rays.append((1 / rho).v)
    return eq, q11, rays, (beta * (-2 * beta + (beta - 4 * alpha + 2) / rho)).v


def system(x):
    F = equations([D(t) for t in x])[0]
    J = [
        [y.d for y in equations([D(t, int(i == j)) for i, t in enumerate(x)])[0]]
        for j in range(len(x))
    ]
    return arb_mat([[y.v] for y in F]), arb_mat(J).transpose()


def solve(raw, sign):
    x = list(map(arb, raw))
    assert len(x) == 10
    for _ in range(6):
        f, J = system(x)
        x = [(t - h).mid() for t, h in zip(x, J.solve(f).entries())]
    f, J = system(x)
    r = arb(2) ** -100
    box = [t + arb(0, r) for t in x]
    M = arb_mat([[c.mid() for c in row] for row in J.inv().tolist()])
    assert all(abs(c) < r / 8 for c in (M * f).entries())
    Q = M * system(box)[1]
    assert all(
        sum(abs(t - int(i == j)) for j, t in enumerate(row)) < arb("0.25")
        for i, row in enumerate(Q.tolist())
    )
    _, (a, b), rays, shift = equations([D(t) for t in box], True)
    assert a * b * sign > 0
    row = rays if a > 0 else [-y for y in rays]
    print("R11", float(a), float(b), "signed row", *[float(t) for t in row])
    return row, shift if a > 0 else -shift, 1 / box[2]


if __name__ == "__main__":
    cases = json.loads(Path(__file__).with_name("twin_x_seeds.json").read_text())
    assert len(cases) == 2 and all(len(group) == 5 for group in cases)
    for sign, group in zip([1, -1], cases):
        rays, shifts, slopes = zip(*(solve(raw, sign) for raw in group))
        for vals in (shifts, slopes):
            assert any(v > arb("0.1") for v in vals)
            assert any(v < arb("-0.1") for v in vals)
        print("signed root shifts", [float(v) for v in shifts])
        aug = arb_mat([row + [arb(1)] for row in rays]).transpose()
        masses = aug.solve(arb_mat([[0], [0], [0], [0], [1]])).entries()
        print("sign", sign, "masses", *[float(v) for v in masses])
        assert all(v > arb("0.02") for v in masses)
    print("PASS")
