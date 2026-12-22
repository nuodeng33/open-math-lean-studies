"""Checks of the coupled leading systems in ONE-MINOR-56.md.
Run beside twin_x.py, using python-flint and assertions enabled.
"""

from pathlib import Path

from flint import arb, arb_mat, ctx

from twin_x import D, quotient

if not __debug__:
    raise RuntimeError("enable assertions")
ctx.prec = 384


def square(x, v, j, lam, p, o, rho, alpha, beta):
    l = p * (j + x * v) - v * v / 2 - x * j
    r = v * j + (x + p) * l - 2 * o * (j + x * v) - lam / 2
    k = alpha * r - j * j / 2 - (v + p * x + 2 * o) * l + o * (j + x * v)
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
    a = [
        sum(
            (poly[i] * poly[m - i] for i in range(max(0, m - 10), min(m, 10) + 1)), D(0)
        )
        for m in range(13)
    ]
    a[7] -= lam
    a[4] -= a[3] - rho * a[5]
    a[6] -= p * a[5]
    a[7] -= 2 * o * a[5]
    a[8] -= o * a[5] + alpha * a[7]
    a[9] -= beta * a[7]
    a[10] += beta * a[7]
    return [j - v + rho * l] + [a[i] / 2 for i in (4, 9, 10, 11)], a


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
        assert all(0 in v.v for v in (Z[3] - 2 * o * Z[5] - B, Z[4] - p * Z[5]))
        cneg = [D(0)] * 6 + [D(-1), D(-2), -gamma, -delta, -rho * delta]
        d = quotient(cneg, a, b, c) + [D(0)]
        dn = rho * delta - sum(
            w * (d[6 + i] - d[7 + i]) for i, w in enumerate([c, b, a, 1])
        )
        for v in [o, rho, 1 + 2 * p, B, dn]:
            assert abs(v.v) > arb(2) ** -30
    lambdas = []
    ratios = []
    for i in (4, 8):
        block, rows = square(*values[i : i + 4], p, o, rho, alpha, beta)
        eq += block
        if check:
            assert all(0 in rows[k].v for k in (4, 6, 8, 9, 10, 11))
            la = values[i + 3].v
            assert abs(la) > arb(2) ** -40
            lambdas.append(la)
            ratios.append(rows[12].v / la)
    return eq, lambdas, ratios


def system(x):
    f = equations([D(t) for t in x])[0]
    J = [
        [y.d for y in equations([D(t, int(i == j)) for i, t in enumerate(x)])[0]]
        for j in range(12)
    ]
    return arb_mat([[y.v] for y in f]), arb_mat(J).transpose()


def sign(v):
    assert 0 not in v
    return 1 if v > 0 else -1


def verify(line):
    x = [arb(v) for v in line.split()]
    assert len(x) == 12
    for _ in range(6):
        f, J = system(x)
        x = [(v - z).mid() for v, z in zip(x, J.solve(f).entries(), strict=True)]
    f, J = system(x)
    P = arb_mat([[t.mid() for t in row] for row in J.inv().tolist()])
    r = arb(2) ** -108
    box = [t + arb(0, r) for t in x]
    assert all(abs(v) < r / 8 for v in (P * f).entries())
    W = P * system(box)[1]
    assert all(
        sum(abs(v - int(i == j)) for j, v in enumerate(row)) < arb(1) / 8
        for i, row in enumerate(W.tolist())
    )
    _, (a, b), (g, h) = equations([D(v) for v in box], True)
    mu = (g + h) / (g - h)
    cs = sign((g - h) * b)
    rho = box[2]
    print(
        "lambda",
        a.str(8),
        b.str(8),
        "Gamma",
        g.str(8),
        h.str(8),
        "rho",
        rho.str(8),
        "mu",
        mu.str(8),
    )

    if a * b < 0:
        assert abs(mu) > 1
        return -1, cs, sign((g + h) * rho)
    assert a * b > 0
    return 1, sign(mu * cs - 1), sign(rho * a)


if __name__ == "__main__":
    rows = Path(__file__).with_name("one-minor-seeds.txt").read_text().splitlines()
    signatures = [verify(line) for line in rows]
    print("signatures", signatures)
    assert all(
        q in signatures
        for q in [
            (-1, 1, -1),
            (-1, -1, 1),
            (1, 1, -1),
            (1, -1, -1),
            (1, 1, 1),
            (1, -1, 1),
        ]
    )
    print("PASS")
