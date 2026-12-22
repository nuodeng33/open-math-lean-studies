"""TWIN-X: solve the 23 unreduced shape equations independently of twin_x.py.
Uses only the published ten starting arrays. Python-flint with assertions.
"""

import json
from pathlib import Path

from flint import arb as B
from flint import arb_mat as Mat
from flint import arb_poly as P
from flint import ctx

if not __debug__:
    raise RuntimeError("enable assertions")
ctx.prec = 384


def basis(k):
    out = [0] * 21
    out[k] = 1
    return out


def add(*parts):
    return [sum(c * v[i] for c, v in parts) for i in range(21)]


def conv(v, w):
    return [sum(v[k] * w[j - k] for k in range(j + 1)) for j in range(21)]


def reduce_poly(f, columns):
    u = f
    for i, v in columns:
        u = add((1, u), (-u[i], v))
    return u


def compute(x, sgn):
    p, o, rho, gamma, delta, a, b, c, m, z, n, alpha, beta = x[:13]
    q = add((1, basis(4)), (1, basis(3)))
    l = add(
        (1, basis(5)), (-rho, basis(4)), (p, basis(6)), (2 * o, basis(7)), (o, basis(8))
    )
    h = add((1, basis(7)), (alpha, basis(8)), (beta, basis(9)), (-beta, basis(10)))
    r = basis(14)
    octic = add(
        (1, basis(8)),
        (2, basis(7)),
        (gamma, basis(6)),
        (delta, basis(5)),
        (rho * delta, basis(3)),
    )
    fourth = conv(add((1, octic), (m, q)), add((1, basis(2)), (-3, basis(1))))
    fourth = add((1, fourth), (z, octic))
    equations = [o * gamma - p, o * delta - 1]
    diff = add((1, fourth), (-fourth[7], h))
    equations += [diff[j] for j in (10, 8, 6, 5)]
    # Positive part of the quotient and the actual remainder.
    w = add((1, q), (a, basis(2)), (b, basis(1)), (c, basis(0)))
    f = add((1, r), (-n, octic))
    u = [0] * 21
    for i in range(10, 0, -1):
        u[i] = f[i + 4]
        for j in range(5):
            f[j + i] -= u[i] * w[j]
    cols = [(5, l), (7, h), (3, q)]
    g = reduce_poly(u, cols)
    equations += [g[j] for j in [8, 9, 6, 4]] + [f[4] - f[3]]
    columns = []
    for i, sign in ((13, 1), (18, sgn)):
        a2, a3, a5, a7, amplitude = x[i : i + 5]
        d = add((1, basis(1)), (a2, basis(2)), (a3, q), (a5, l), (a7, h))
        v = reduce_poly(conv(d, d), [(14, r), *cols])
        equations += [amplitude * v[j] for j in (4, 6, 8, 9, 10)]
        equations.append(amplitude * v[11] - sign)
        columns.append((v[11], v[12]))
    return equations, columns, fourth[7]


def propose(raw, sgn):
    p, o, rho, a, *xx = map(B, raw)
    gamma, delta, z = p / o, 1 / o, (6 - rho) / (1 + 2 * p)
    m = 3 * delta - z * gamma
    D = delta - 3 * gamma + 2 * z
    A = gamma - 6 + z
    alpha, beta = A / D, -1 / D
    b = 2 * a - 1 - D - 2 * (1 - a - A)
    c = a * a - 3 * a + 2 * b + 1 - gamma * (1 - a - A)
    x = [p, o, rho, gamma, delta, a, b, c, m, z, B(0), alpha, beta]
    for i in (0, 3):
        a2, a3, a4 = xx[i : i + 3]
        a5 = (a3 - a4) / rho
        a7 = (
            alpha * (a3 * a4 + (a2 + p) * a5 - 2 * o * (a4 + a2 * a3))
            - a4 * a4 / 2
            - (a3 + p * a2 + 2 * o) * a5
            + o * (a4 + a2 * a3)
        )
        x.extend([a2, a3, a5, a7, B(0)])
    y0, cols, _ = compute(x, sgn)
    x[10] = B(1)
    y1 = compute(x, sgn)[0]
    x[10] = -y0[10] / (y1[10] - y0[10])
    x[17] = 1 / cols[0][0]
    x[22] = sgn / cols[1][0]
    return [t.mid() for t in x]


def system(x, sgn):
    f = Mat([[c] for c in compute(x, sgn)[0]])
    # The coefficient of h in a polynomial evaluation on x+h e_i.
    rows = []
    for i in range(23):
        g = [P([t, int(i == j)]) for j, t in enumerate(x)]
        vals = compute(g, sgn)[0]
        rows.append([v[1] for v in vals])
    return f, Mat(rows).transpose()


def proof(raw, sgn):
    x = propose(raw, sgn)
    for _ in range(4):
        f, J = system(x, sgn)
        x = [(v - w).mid() for v, w in zip(x, J.solve(f).entries(), strict=True)]
    rad = B(2) ** -100
    f, J = system(x, sgn)
    P0 = Mat([[v.mid() for v in row] for row in J.inv().tolist()])
    assert all(abs(x) < rad / 8 for x in (P0 * f).entries())
    box = [t + B(0, rad) for t in x]
    Q = P0 * system(box, sgn)[1]
    lips = max(
        sum(abs(t - int(i == j)).upper() for j, t in enumerate(row)).upper()
        for i, row in enumerate(Q.tolist())
    )
    assert lips < B(2) ** -64
    _, cols, b = compute(box, sgn)
    assert all(
        abs(k) > B(2) ** -30 for k in [box[1], box[2], b, cols[0][0], cols[1][0]]
    )
    assert box[17] * box[22] > 0
    side = 1 if box[17] > 0 else -1
    a, v, r = box[11], box[12], box[2]
    return (
        [
            side * x
            for x in (a, cols[0][1] / cols[0][0], cols[1][1] / cols[1][0], 1 / r)
        ],
        side * v * (-2 * v + (v - 4 * a + 2) / r),
        1 / r,
        lips,
    )


def main():
    data = json.loads(Path(__file__).with_name("twin_x_seeds.json").read_text())
    assert len(data) == 2
    for group, sgn in zip(data, [1, -1], strict=True):
        assert len(group) == 5
        rows, shifts, low, lips = zip(*(proof(raw, sgn) for raw in group), strict=True)
        weights = (
            Mat([row + [1] for row in rows])
            .transpose()
            .solve(Mat([[0], [0], [0], [0], [1]]))
            .entries()
        )
        for axis in (shifts, low):
            assert any(z > B("0.1") for z in axis) and any(z < B("-0.1") for z in axis)
        assert all(v > B("0.02") for v in weights)
        print(
            "sign",
            sgn,
            "full 23-variable solves",
            len(rows),
            "Lipschitz diagnostic",
            float(max(lips).upper()),
            "weights",
            *[float(x) for x in weights],
        )
    print("PASS")


if __name__ == "__main__":
    main()
