"""Entire (8,6) edge using univariate polynomials and interval tests."""

from pathlib import Path

from flint import arb, arb_mat, ctx

from seven_cubic_reverse import evaluate

ctx.prec = 224
if not __debug__:
    raise RuntimeError("enable assertions")
n = 43


def nodes(m):
    # rational multiples of pi
    return [(arb.pi() * (2 * j + 1) / (2 * m)).cos() for j in range(m)]


def cosmat(m, d):
    c = [(arb.pi() * k / (2 * m)).cos() for k in range(4 * m)]
    return arb_mat(
        [[c[((2 * j + 1) * k0) % (4 * m)] for k0 in range(d)] for j in range(m)]
    )


def axis(a, b):
    for low, r, c0, c1, p0, p1 in [
        (-8, 8, 1, 0, 0, 1),
        (8, 24, 2, -1, 1, 0),
        (24, 40, -1, 0, 4, -1),
        (40, 56, -6, 1, -1, 0),
    ]:
        if low <= a < b <= r:
            return (c0, c1, p0, p1)
    raise ValueError((a, b))


def begin(raw, a, b):
    c0, c1, p0, p1 = axis(a, b)

    def off(t):
        q = (a + b + (b - a) * t) / 16
        return arb_mat(
            [
                [
                    int(i == 3)
                    - (c0 + c1 * q) * int(i == 8)
                    - (p0 + p1 * q) * int(i == 6)
                ]
                for i in range(n)
            ]
        )

    def newton(x, t, count):
        shift = off(t)
        for _ in range(count):
            val, J = evaluate(x)
            dx = J.solve(val + shift)
            x = [(a - b).mid() for a, b in zip(x, dx.entries(), strict=True)]
        return x

    center = newton([arb(m) / 10**17 for m in raw], arb(0), 4)
    return center, newton, off


def verify(line, expected):
    a, b, p, *raw = map(int, line.split())
    assert len(raw) == n and p % 2 == 0 and p > 2
    assert a == expected
    center, newton, off = begin(raw, a, b)
    z = [None] * p
    inv = [None] * p
    ts = nodes(p)
    for order in [range(p // 2 - 1, -1, -1), range(p // 2, p)]:
        recent = center
        tangent = None
        last = arb(0)
        for i in order:
            if tangent is None:
                x = recent
            else:
                x = [
                    (v + c * (ts[i] - last)).mid()
                    for v, c in zip(recent, tangent, strict=True)
                ]
            x = newton(x, ts[i], 7)
            R, J = evaluate(x)
            assert all(abs(e) < arb(2) ** -100 for e in (R + off(ts[i])).entries()), (
                a,
                b,
                i,
            )
            B = J.inv()
            z[i] = x
            inv[i] = [e.mid() for e in B.entries()]
            tangent = [-e.mid() for e in (B * (off(arb(1)) - off(arb(0)))).entries()]
            recent = x
            last = ts[i]
    # interpolation coefficients at Gauss-Chebyshev points
    C = cosmat(p, p).transpose() * (arb(2) / p)
    for j in range(p):
        C[0, j] = arb(1) / p
    Z = C * arb_mat(z)
    B = C * arb_mat(inv)
    assert Z[0, 23] - sum(abs(Z[i, 23]) for i in range(1, p)) > arb(2) ** -32
    # The maps at the integer degree-44 chart have total degree <=9.
    # The matrix products in the test have degree at most 10(p-1).
    m = 10 * (p - 1) + 1
    assert 2 * m - 1 < 64**2
    F = cosmat(m, p)
    Id = arb_mat([[int(i == j) for i in range(n)] for j in range(n)])
    rad = arb(2) ** -48
    nodes_z = (F * Z).tolist()
    roots = nodes(m)
    for j0 in range(0, m, 30):
        T = arb_mat([[F[i, j] for j in range(p)] for i in range(j0, min(m, j0 + 30))])
        At = (T * B).tolist()
        for j, row in enumerate(At, j0):
            A = arb_mat(n, n, row)
            x = nodes_z[j]
            r, _ = evaluate(x)
            box = [v + arb(0, rad) for v in x]
            _, J = evaluate(box)
            # Compare each enclosure separately. Intersecting balls need not be ordered.
            assert all(sum(map(abs, v)) < 2**26 for v in A.tolist()), (
                a,
                b,
                p,
                j,
                "norm",
            )
            assert all(
                abs(e) < arb(2) ** -57 for e in (A * (r + off(roots[j]))).entries()
            ), (a, b, p, j, "residual")
            assert all(
                sum(map(abs, v)) < arb(2) ** -8 for v in (Id - A * J).tolist()
            ), (a, b, p, j, "defect")
    print("certified", a, b, "p", p, "nodes", m, flush=True)
    return b


if __name__ == "__main__":
    lines = (
        Path(__file__)
        .with_name("octic-edge-seeds.txt")
        .read_text(encoding="utf8")
        .splitlines()
    )
    next_left = -8
    for line in lines:
        next_left = verify(line, next_left)
    assert next_left == 56
    print("PASS: entire (8,6) square boundary, node bounds 2^26, 2^-57, 2^-8.")
