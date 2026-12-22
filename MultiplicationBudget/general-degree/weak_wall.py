"""The regular projected-position wall in weak degree-44 pencils.
All input quantities are integer numerators with common denominator 10^15.
"""

import json
from pathlib import Path

from flint import acb, acb_poly, arb, arb_mat, arb_poly, ctx

ctx.prec = 600


def mon(i):
    return arb_poly([0] * i + [1])


class Jet:
    def __init__(self, x, d=None):
        self.x = x
        self.d = d or {}

    def __add__(self, b):
        if isinstance(b, int):
            assert b == 0
            return self
        d = self.d.copy()
        for i, x in b.d.items():
            d[i] = d.get(i, 0) + x
        return Jet(self.x + b.x, d)

    __radd__ = __add__

    def __mul__(self, b):
        d = {i: y * b.x for i, y in self.d.items()}
        for i, a in b.d.items():
            d[i] = d.get(i, 0) + self.x * a
        return Jet(self.x * b.x, d)


def model(vals):
    z = [Jet(arb_poly([v]), {i: mon(0)}) for i, v in enumerate(vals)]
    assert len(z) in (45, 46)

    def part(j, es):
        return sum(t * v for t, v in zip(z[j : j + len(es)], es, strict=True))

    X = [Jet(mon(i)) for i in range(9)]
    E = [X[i] for i in (4, 2, 1, 0)]
    H = X[8] + part(0, [X[i] for i in (6, 5, 3, 4, 2, 1)])
    L = X[4] + part(6, E[1:3])
    T = H * L
    U = [H, L, X[2], X[1]]
    V = [T, H, *E]
    low = [H * H, H * X[2], H * X[1], L * X[2], L * X[1], X[3]]
    F = T * (T + part(14, U)) + part(21, low) + part(33, V)
    G = T * (H + part(18, U[1:])) + part(27, low) + part(39, V)
    Y = F * G + part(8, V)
    assert Y.x[44] == 1 and Y.x[43] == 0
    if len(z) == 46:
        ell = z[45]
        Hpos = z[14] + ell
        Lpos = z[15] + ell * z[18]
        Xpos = z[17] + ell * z[20]

        def times(n, a):
            return Jet(arb_poly([n])) * a

        p = Hpos * Hpos + times(-4, z[21] + ell * z[27])
        d = (
            times(2, Lpos * Xpos)
            + times(-1, z[1] + times(-2, z[7])) * Lpos * Lpos
            + times(-4, z[25] + ell * z[31])
        )
        rows = [[Y.d[j][i] for j in range(1, 45)] + [arb(0)] for i in range(43)]
        rows.extend([[w.d.get(j, arb_poly())[0] for j in range(1, 46)] for w in (p, d)])
        return arb_mat(45, 1, [Y.x[i] for i in range(43)] + [p.x[0], d.x[0]]), arb_mat(
            rows
        )
    return arb_mat(43, 1, [Y.x[i] for i in range(43)]), arb_mat(
        [[Y.d[j][i] for j in range(2, 45)] for i in range(43)]
    )


def norm(M):
    return max(
        sum(abs(M[i, j]) for j in range(M.ncols())).upper() for i in range(M.nrows())
    )


def contract(vals, vfix=None):
    z = [arb(x) / 10**15 for x in vals]
    n = 45 if len(z) == 46 else 43
    positive = n == 43 and vfix is None
    if positive:
        assert z[0] > 0 and z[0] < 2
    else:
        assert z[0] == arb(-3) / 4
    fixed = len(z) - n
    if vfix is not None:
        z[1] = vfix.mid()
    for _ in range(8):
        f, J = model(z)
        z = z[:fixed] + [
            (x - t).mid() for x, t in zip(z[fixed:], J.solve(f).entries(), strict=True)
        ]
    f, J = model(z)
    B = J.inv().mid()
    r = arb(2) ** (-270 if n == 45 else -220 if positive else -180)
    box = z[:fixed] + [t + arb(0, r) for t in z[fixed:]]
    inp = z[:]
    if vfix is not None:
        box[1] = inp[1] = vfix + arb(0, arb(2) ** -255)
    f = model(inp)[0]
    _, Jb = model(box)
    eye = arb_mat([[int(i == j) for i in range(n)] for j in range(n)])
    assert (
        norm(B * f) < r / 16
        and norm(B) < arb(2) ** (30 if positive else 25)
        and norm(eye - B * Jb) < arb(1) / 4
    )
    return box, Jb


def verify(z, Jwall=None):
    U = z[0] - 2 * z[6]
    V = z[1] - 2 * z[7]
    h = z[2] - z[0] * z[7] - z[1] * z[6] + 2 * z[6] * z[7]
    j = U * V - 2 * h
    assert all(0 not in f for f in (U, V, h, j))
    P = z[14:18]
    R = [arb(1), *z[18:21]]
    M = z[21:27]
    N = z[27:33]

    def q(r, s, x, y):
        return [
            r * r,
            2 * r * x,
            2 * r * y,
            2 * s * x - U * s * s,
            2 * s * y - V * s * s,
            2 * x * y - h * s * s,
        ]

    r, s, x, y = R
    skip = [0, 1, 3, 4, 5]
    # A lift at the infinite position would need N in the image modulo HX.
    rows = [
        [2 * r, 2 * x, 0, 0, 0],
        [0, 0, 2 * x - 2 * U * s, 2 * y - 2 * V * s, -2 * h * s],
        [0, 2 * r, 2 * s, 0, 2 * y],
        [0, 0, 0, 2 * s, 2 * x],
        [N[i] for i in skip],
    ]
    assert 0 not in arb_mat(rows).det()
    Q = q(*[arb_poly([a, b]) for a, b in zip(P, R, strict=True)])
    p, a, b, c, d, e = [
        f - arb_poly([4 * m, 4 * n]) for f, m, n in zip(Q, M, N, strict=True)
    ]
    D = (
        a**4 * d * j
        + a**2
        * p
        * (
            c * c * (V * j)
            + c * d * (2 * U * (3 * h - U * V))
            - c * e * (2 * j)
            + d * d * U**3
            - d * e * (2 * U**2)
        )
        + 4 * c * p**2 * (c * h - e * U) ** 2
    )
    assert 0 in D[10] and 0 not in D[9] and 0 not in p[1] ** 2 - 4 * p[0]
    A = a * a * j + 2 * p * U * (c * h - U * e)
    B = a * (d * U * U - c * j)
    H = (a * b - 2 * p * e) * A * A - 2 * h * p * p * B * B
    D, p, a, A, H, b, d = [acb_poly(f) for f in (D.truncate(10), p, a, A, H, b, d)]
    disks = []
    cnt = real = walls = 0
    for r in D.roots(tol=arb(2) ** -92, maxprec=550):
        eps = arb(2) ** -62
        onreal = abs(r.imag.mid()) < eps
        zeta = acb(r.real.mid(), 0 if onreal else r.imag.mid())
        assert onreal or abs(zeta.imag) > eps
        assert all(abs(zeta - v) > 2 * eps for v in disks)
        disks.append(zeta)
        dD = D(acb_poly([zeta, 1]))
        assert abs(dD[1]) * eps > sum(abs(dD[i]) * eps**i for i in range(10) if i != 1)
        box = zeta + acb(arb(0, eps), arb(0, eps))
        assert all(0 not in pol(box) for pol in (a, A, H))
        if Jwall is not None and abs(z[-1] - zeta.real) + abs(zeta.imag) < eps:
            assert onreal and 0 in p(box) and 0 not in b(box)
            assert 0 in d(box)
            J = model(z[:45])[1]
            slope = (
                -(a(box).real ** 4)
                * j
                * Jwall.det()
                / (J.det() * D.derivative()(box).real)
            )
            assert slope > arb("1.59") and slope < arb("1.60")
            print("crossing", z[1].str(10), z[-1].str(10), "dp/dv", slope.str(7))
            walls += 1
        else:
            assert 0 not in p(box)
            if onreal:
                assert 0 not in p(box).real
                cnt += int(p(box).real > 0)
        real += int(onreal)
    assert len(disks) == 9 and walls == int(Jwall is not None)
    return real, cnt


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    seeds = json.loads(Path(__file__).with_name("weak-wall-seeds.json").read_text())
    wall, M = contract(seeds[-1])
    assert verify(wall, M) == (9, 8)
    assert (
        wall[1] > arb(".43138")
        and wall[1] < arb(".43139")
        and wall[2] - wall[0] * wall[7] - wall[1] * wall[6] + 2 * wall[6] * wall[7] < 0
    )
    hs = [wall[3]]
    assert len(seeds) == 10
    for k, raw in zip([*range(8), 9], seeds[:-1], strict=True):
        z, J = contract(raw, wall[1])
        real, n = verify(z)
        assert n == k and all(0 not in z[3] - h4 for h4 in hs)
        hs.append(z[3])
        assert z[1] > 0 and z[2] - z[0] * z[7] - z[1] * z[6] + 2 * z[6] * z[7] < 0
        print("admissible", k, "real", real, "h4", z[3].str(7))
    positive = json.loads(
        Path(__file__).with_name("weak-positive-seeds.json").read_text()
    )
    assert [k for k, _, _ in positive] == list(range(10))
    for k, real, z0 in positive:
        z, _ = contract(z0)
        assert z[2] - z[0] * z[7] - z[1] * z[6] + 2 * z[6] * z[7] > 0
        assert verify(z) == (real, k)
        print("positive head", k, "real", real, "u", z[0].str(7))
    print("PASS")
