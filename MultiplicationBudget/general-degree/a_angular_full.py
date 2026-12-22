"""Three regular paths covering the projective line of angles in history A."""

import itertools
from functools import lru_cache
from pathlib import Path

from flint import arb, arb_mat, arb_poly, ctx

ctx.prec = 224
if not __debug__:
    raise RuntimeError("assertions required")
# Compile one scalar tape and evaluate on real balls or polynomials.
ops = []


class W:
    def __init__(self, i):
        self.i = i

    def __add__(self, v):
        return op(1, self, v)

    def __mul__(self, v):
        return op(2, self, v)

    def __neg__(self):
        return op(2, self, -1)

    def __sub__(self, v):
        return op(1, self, -v)

    def __rsub__(self, v):
        return op(1, -self, v)

    __radd__ = __add__
    __rmul__ = __mul__


def op(kind, a, b):
    ops.append(
        (
            kind,
            a.i if isinstance(a, W) else float(a),
            b.i if isinstance(b, W) else float(b),
        )
    )
    return W(len(ops) + 11)


def system():
    h, B, d, j, x, f, g, y, a, omega, sigma, k = map(W, range(12))
    chi = g - d * B + h * (2 * B - f)
    b = 0.5 - f
    A = 2 * (d + a)
    V = 2 * (g + a * f + b * d) + A * 0.5
    D = [0, 0, k, x, j, d, 1]
    M = [0] * 8 + [1]

    def c(P, Q, i):
        return sum(
            P[j] * Q[i - j] for j in range(max(0, i - len(Q) + 1), min(i + 1, len(P)))
        )

    for i in reversed(range(8)):
        M[i] = (c(D, D, i + 8) - c(M, M, i + 8) + (A if i == 7 else 0)) * 0.5
    alpha = M[6] - d * a - omega
    L = omega - j
    equations = [M[5] - x - L * h - omega * a - alpha * d]
    D[1] = (c(M, M, 7) - c(D, D, 7)) * 0.5
    D[0] = (c(M, M, 6) - c(D, D, 6)) * 0.5
    equations.extend(
        [
            c(M, M, 5) - c(D, D, 5),
            c(M, M, 4) - c(D, D, 4) + sigma,
            c(M, M, 3) - c(D, D, 3) + sigma * h,
        ]
    )
    R = [0] * 7
    E = [0, 0, y, g, f]
    for i in reversed(range(7)):
        R[i] = (
            c(D, E, i + 8)
            - c(M, R, i + 8)
            + (0.5 if i == 6 else V * 0.5 if i == 5 else 0)
        )
    E[1] = c(M, R, 7) - c(D, E, 7)
    E[0] = c(M, R, 6) - c(D, E, 6)
    equations.extend(
        [
            R[4] - y - L * B - a * g - b * omega - alpha * f,
            R[3] - E[1] - L * chi - a * (y + L * B) - b * (x + L * h) - alpha * g,
        ]
    )
    equations.extend(
        [
            c(M, R, i)
            - c(D, E, i)
            + (sigma * B * 0.5 if i == 2 else sigma * chi * 0.5 if i == 1 else 0)
            for i in reversed(range(1, 6))
        ]
    )
    return [p.i for p in equations], A.i, V.i


eq, iu, iv = system()


def run(x, jac=True):
    vals = list(x)
    for kind, a, b in ops:
        aa = vals[a] if type(a) == int else a
        bb = vals[b] if type(b) == int else b
        vals.append(aa + bb if kind == 1 else aa * bb)
    result = [vals[i] for i in eq]
    if not jac:
        return result, vals[iu], vals[iv]
    grads = [{i: 1} for i in range(12)]
    for kind, a, b in ops:
        if kind == 1:
            row = grads[a].copy() if type(a) == int else {}
            if type(b) == int:
                for i, v in grads[b].items():
                    row[i] = row.get(i, 0) + v
        else:
            ea = type(a) == int
            eb = type(b) == int
            bb = vals[b] if eb else b
            row = {i: bb * v for i, v in grads[a].items()} if ea else {}
            if eb:
                aa = vals[a] if ea else a
                for i, v in grads[b].items():
                    row[i] = row.get(i, 0) + aa * v
        grads.append(row)
    return result, [[grads[i].get(j, 0) for j in range(12)] for i in eq]


@lru_cache(None)
def nodes(m):
    ts = [(arb(2 * i + 1) / (2 * m)).cos_pi() for i in range(m)]
    z = arb_poly([0, 1])
    L = [arb_poly([1]), z]
    for _ in range(2, m):
        L.append(2 * z * L[-1] - L[-2])
    B = [
        (
            1
            + 2
            * sum(
                (L[k] * (arb((2 * i + 1) * k) / (2 * m)).cos_pi() for k in range(1, m)),
                arb_poly([]),
            )
        )
        * (arb(1) / m)
        for i in range(m)
    ]
    return [a.mid() for a in ts], B


def sample(x0, x1, v0, v1, t):
    d = (1 + t) * 0.5
    v = [a * (1 - d) + b * d for a, b in zip(v0, v1)]
    x = [a * (1 - d) + b * d for a, b in zip(x0, x1)]
    c = sum((a * u * (1 - d) + b * w * d) for a, b, u, w in zip(x0, x1, v0, v1))
    for k in range(8):
        y, J = run(x)
        rhs = arb_mat([[q] for q in [*y, sum(a * b for a, b in zip(x, v)) - c]])
        P = arb_mat([*J, v]).inv()
        step = (P * rhs).entries()
        if max(abs(w).upper() for w in step) < arb(2) ** -116:
            return [*x, *P.entries()]
        x = [(q - w).mid() for q, w in zip(x, step)]
    raise ArithmeticError("interpolation proposal")


def mag(poly):
    return sum((abs(a).upper() for a in poly.coeffs()), arb(0)).upper()


def check(data0, data1, m=23, level=-37):
    x0, v0 = data0
    x1, v1 = data1
    ts, B = nodes(m)
    tmp = [sample(x0, x1, v0, v1, t) for t in ts]

    def blend(y):
        return arb_poly(
            [q.mid() for q in sum((c * b for c, b in zip(y, B)), arb_poly([])).coeffs()]
        )

    lst = [blend(row) for row in zip(*tmp)]
    x = lst[:12]
    P = [lst[12 + i * 12 : 24 + i * 12] for i in range(12)]
    d = arb_poly([0.5, 0.5])
    v = [a * (1 - d) + b * d for a, b in zip(v0, v1)]
    y, u, w = run(x, False)
    y.append(
        sum(
            v[j] * x[j] - (x0[j] * v0[j] * (1 - d) + x1[j] * v1[j] * d)
            for j in range(12)
        )
    )
    radius = arb(2) ** level
    err = max(mag(sum(a * b for a, b in zip(row, y))) for row in P)
    _, J = run([a + arb(0, radius) for a in x])
    J.append(v)
    loss = arb(0)
    for i, row in enumerate(P):
        vals = []
        for j, col in enumerate(zip(*J)):
            vals.append(
                mag(sum((a * b for a, b in zip(row, col)), arb_poly([])) - int(i == j))
            )
        loss = max(loss, sum(vals).upper())
    z = [v + arb(0, radius) for v in x]
    _, u, w = run(z, False)
    assert err < radius / 8 and loss < arb(1) / 8
    e0 = sample(x0, x0, v0, v0, arb(0))
    e1 = sample(x1, x1, v1, v1, arb(0))
    for i in range(12):
        assert abs(x[i](-1) - e0[i]) < radius / 8 and abs(x[i](1) - e1[i]) < radius / 8

    def enc(u):
        return u[0] + arb(0, mag(u - u[0]))

    okP = enc(u) < -arb(1) / 16
    okQ = enc(w) > arb(1) / 16
    h, B, d, j, _R, f, g, y, a, _omega, _sigma, _k = z
    b = 0.5 - f
    chi = g - d * B + h * (2 * B - f)

    def guard(X, Y):
        return chi - h * Y - B * X + 2 * X * Y

    hp = enc(guard(d - h, f - B))
    hL = enc(guard(a, b))
    t = [row[-1] for row in P]
    du = 2 * (t[2] + t[8])
    dw = 2 * (t[6] + a * t[5] + f * t[8] + b * t[2] - d * t[5]) + du * 0.5
    ang = enc(u * dw - w * du)
    change = mag(u) * (4 + 2 * (mag(a - d) + mag(f) + mag(b))) + mag(w) * 4
    margin = change * loss / (1 - loss) * max(mag(a) for a in t)
    assert abs(ang) > margin + arb(2) ** -20
    assert abs(hp) > arb(1) / 1000 and abs(hL) > arb(1) / 1000
    assert okP or okQ
    assert abs(enc(h)) > arb(1) / 2
    if 0 in enc(u):
        assert abs(enc(w)) > arb(1) / 2
        assert abs(enc(h)) < 4 and abs(enc(B)) > arb(1) / 4
    assert max(mag(v) for v in z) < 32
    assert max(mag(a) for a in v) < 2
    assert max(sum(mag(q) for q in row) for row in P) < 2**30
    return err / radius, loss


def endpoint(data):
    x, v = data
    z = sample(x, x, v, v, arb(0))[:12]
    _, u, w = run([t + arb(0, arb(2) ** -37) for t in z], False)
    return u, w / u


def verify():
    p = Path(__file__).with_name("a-angular-seeds.txt")
    tracks = {1: [], 2: [], 3: []}
    for line in p.read_text(encoding="ascii").splitlines():
        k, *raw = map(int, line.split())
        assert len(raw) == 24
        z = [(arb(i) / 10**14).mid() for i in raw]
        tracks[k].append((z[:12], z[12:]))
    assert [len(row) for row in tracks.values()] == [42, 14, 9]
    for k, pts in tracks.items():
        U0, r0 = endpoint(pts[0])
        U1, r1 = endpoint(pts[-1])
        if k == 1:
            assert U0 < 0 < U1 and 1000 * r0 > 933 and 1000 * r1 < 1002
        elif k == 2:
            assert U0 < 0 and U1 < 0 and 1000 * r0 > 1040 and 1000 * r1 < 942
        else:
            assert U0 > 0 and U1 > 0 and 1000 * r0 > 953 and 1000 * r1 < 919
        print("Arc", k, "endpoint slopes", r0.str(7), r1.str(7), flush=True)
        bounds = [check(a, b) for a, b in itertools.pairwise(pts)]
        print(
            len(bounds),
            "pieces, maxima of step/r and derivative defect:",
            *(max(v).str(6) for v in zip(*bounds)),
            flush=True,
        )
    print(
        "PASS: all projective directions, both guards, angular rank and third-space tests."
    )


if __name__ == "__main__":
    verify()
