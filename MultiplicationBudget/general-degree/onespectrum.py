"""One genuine product direction, every number of real HX-correctable positions.

The fixed-d chart and the disk test adapt one_direction.py and position_counts.py.
Run with python-flint and assertions enabled. Newton iterations and complex
root approximations only propose centers. The certificates use intervals.
"""

import json
from itertools import product
from pathlib import Path

from flint import acb, acb_poly, arb, arb_mat, arb_poly, ctx

if not __debug__:
    raise RuntimeError("enable assertions")

N = 43


def X(j):
    return arb_poly([0] * j + [1])


def form(c, basis):
    return sum((v * a for v, a in zip(basis, c, strict=True)), arb_poly())


def data(z):
    x, S, Q = X(1), X(2), X(4)
    L = Q + S * z[43] + x * z[0]
    H = X(8) + form(z[1:7], [X(i) for i in (6, 5, 4, 3, 2, 1)])
    T = H * L
    U = [H, Q, S, x]
    V = [T, *U, X(0)]
    low = [X(i) for i in range(6, -1, -1)]
    left = T + form(z[7:11], U)
    right = T + form(z[11:15], U)
    A = left * right
    C = form(z[16:23], low)
    G = H * H * (L + z[15]) + H * C + form(z[23:30], low)
    F = A + G * z[30] + form(z[31:37], V)
    Y = F * G + form(z[37:43], V)
    return H, L, T, U, V, low, left, right, A, C, G, F, Y


def evaluate(z):
    H, L, _T, U, V, low, left, right, _A, C, G, F, Y = data(z)
    # dY = G dA + (F+bG) dG + G^2 db + G dF0 + dE.
    Q = F + G * z[30]
    dT = (left + right + z[31]) * G + z[37]
    dH = (
        (right * z[7] + left * z[11] + z[32]) * G
        + z[38]
        + Q * (H * (L + z[15]) * 2 + C)
        + dT * L
    )
    dL = Q * H * H + dT * H
    columns = [dL * X(1)] + [dH * X(i) for i in (6, 5, 4, 3, 2, 1)]
    columns += [right * G * v for v in U] + [left * G * v for v in U]
    columns += [Q * H * H] + [Q * H * v for v in low] + [Q * v for v in low]
    columns += [G * G] + [G * v for v in V] + V
    assert len(columns) == N and max(f.degree() for f in columns) <= 42
    assert Y.degree() == 44 and Y[44] == 1 and Y[43] == 0
    J = arb_mat([[v[i] for v in columns] for i in range(N)])
    return arb_mat([[Y[i]] for i in range(N)]), J


def square(X, u, v, h):
    r, s, x, y = X
    return [
        r * r,
        2 * r * x,
        2 * r * y,
        2 * s * x - u * s * s,
        2 * s * y - v * s * s,
        2 * x * y - h * s * s,
    ]


def eqs(z):
    H, L, T, _U, V, _, _left, _right, _A, _C, G, _F, _Y = data(z)
    x, S = X(1), X(2)
    u, v = H[6] - 2 * L[2], H[5] - 2 * L[1]
    h = H[3] - H[6] * L[1] - H[5] * L[2] + 2 * L[1] * L[2]
    j = u * v - 2 * h
    assert all(0 not in f for f in (L[2], u, v, h, j))

    # The chart uses Q=X^4, while square() is expressed in H,L,X^2,X.
    def ordered(w):
        r, s, a, b = w
        return [r, s, a - L[2] * s, b - L[1] * s]

    U1, U2 = ordered(z[7:11]), ordered(z[11:15])
    delta = [s - t for s, t in zip(U1, U2, strict=True)]
    sigma = [s + t for s, t in zip(U1, U2, strict=True)]
    tail = [H * H, H * S, H * x, L * S, L * x, S * x]
    U = [H, L, S, x]
    basis = [*V, T * T, *[T * r for r in U], *tail]
    rows = [*range(7), *range(8, 15), 16, 20, 24]
    mat = arb_mat([[v[i] for v in basis] for i in rows])
    coords = mat.solve(arb_mat([[G[i]] for i in rows])).entries()
    R, n = coords[7:11], coords[11:]
    assert 1 in R[0] and 0 not in R[0]

    def q(w):
        return square(w, u, v, h)

    def cross(s, t):
        Q, S0, T0 = q([a + b for a, b in zip(s, t, strict=True)]), q(s), q(t)
        return [a - b - c for a, b, c in zip(Q, S0, T0, strict=True)]

    # Infinity would put n modulo HX in the image of multiplication by R.
    cols = [cross([arb(int(i == k)) for k in range(4)], R) for i in range(4)] + [n]
    assert 0 not in arb_mat([[r[i] for i in (0, 1, 3, 4, 5)] for r in cols]).det()

    p, a, b, c, d, e = [
        arb_poly([l, m - 4 * w, r])
        for l, m, w, r in zip(q(delta), cross(sigma, R), n, q(R), strict=True)
    ]
    assert 0 not in p[1] ** 2 - 4 * p[0] * p[2]
    D = (
        a**4 * d * j
        + a**2
        * p
        * (
            c * c * (v * j)
            + c * d * (2 * u * (3 * h - u * v))
            - c * e * (2 * j)
            + d * d * u**3
            - d * e * (2 * u**2)
        )
        + 4 * c * p**2 * (c * h - e * u) ** 2
    )
    assert 0 in D[10] and 0 not in D[9]
    assert 0 in D[0]
    D = arb_poly([0] + [D[i] for i in range(1, 10)])
    A = a * a * j + 2 * p * u * (c * h - u * e)
    B = a * (d * u * u - c * j)
    W = (a * b - 2 * p * e) * A * A - 2 * h * p * p * B * B
    return h, [acb_poly(g) for g in (D, p, a, A, W)]


def count(z):
    h, (D, p, a, A, H) = eqs(z)
    roots = D.roots(tol=arb(2) ** -94, maxprec=550)
    assert len(roots) == 9
    positive = 0
    reals = 0
    true = 0
    centers = []
    eps = arb(2) ** -62
    for w in roots:
        # Numerical roots only propose disk centers. Rouche proves one root each.
        real = abs(w.imag.mid()) < eps
        r = acb(w.real.mid(), 0 if real else w.imag.mid())
        assert real or abs(r.imag) > eps
        assert all(abs(r - y) > 2 * eps for y in centers)
        centers.append(r)
        q = D(acb_poly([r, 1]))
        assert (
            abs(q[0]) + sum(abs(q[j]) * eps**j for j in range(2, 10)) < abs(q[1]) * eps
        )
        box = r + acb(arb(0, eps), arb(0, eps))
        assert 0 not in p(box) and 0 not in a(box) and 0 not in A(box)
        assert (0 in H(box)) == (abs(r) < eps)
        true += int(0 in H(box))
        if real:
            reals += 1
            assert 0 not in p(box).real
            if p(box).real > 0:
                positive += 1
    # The built-in position at zero is genuine. Every other disk excludes zero correction.
    assert true == 1
    return positive, reals, h


def certify(raw):
    assert len(raw) == 44
    z = [(arb(v) / 10**15).mid() for v in raw]
    for _ in range(8):
        f, J = evaluate(z)
        step = J.solve(f).entries()
        z = [(z[i] - step[i]).mid() for i in range(N)] + [z[43]]
    f, J = evaluate(z)
    B = J.inv().mid()
    radius = arb(2) ** -180
    box = [v + arb(0, radius) for v in z[:N]] + [z[43]]
    _, Jbox = evaluate(box)
    I = arb_mat([[int(i == j) for i in range(N)] for j in range(N)])
    for mat, bound in ((I - B * Jbox, arb(1) / 4), (B, 2**24), (B * f, arb(2) ** -380)):
        assert all(sum(abs(x) for x in row) < bound for row in mat.tolist())
    assert arb(2) ** -380 + 2**24 * arb(2) ** -206 + radius / 4 < radius
    return box, count(box)


def main():
    ctx.prec = 650
    entries = json.loads(
        Path(__file__).with_name("one-spectrum-seeds.json").read_text(encoding="ascii")
    )
    for k, sign, n, raw in entries:
        z, (actual, reals, h) = certify(raw)
        assert (actual, reals) == (k, n) and sign * z[43] > 0 and abs(z[43]) < 2
        print("X^44", "k", k, "real roots", n, "d", z[43].str(10), "h", h.str(10))
    assert [(k, s) for k, s, _, _ in entries] == list(product(range(1, 10), (-1, 1)))
    print(
        "All 18 contractions and 162 root disks passed, exactly one true position each."
    )
    print("PASS")


if __name__ == "__main__":
    main()
