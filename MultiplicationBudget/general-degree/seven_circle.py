"""Verified continued roots for a full circle in the two-correction model."""

import json
import sys
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from itertools import pairwise
from pathlib import Path

import numpy as np
from flint import arb as R
from flint import arb_mat as Mat
from flint import arb_poly as P
from flint import ctx

ctx.prec = 210
N = 44
stride = 45
xmon = [P([0] * i + [1]) for i in range(stride)]
X = xmon[1]
E = [xmon[i] for i in (4, 2, 1, 0)]
identity = Mat([[int(i == j) for j in range(N)] for i in range(N)])


def lc(v, z):
    return sum((a * b for a, b in zip(v, z, strict=True)), P([]))


def evaluate(z, jac=True):
    H = xmon[8] + xmon[6] + lc([xmon[i] for i in (5, 3, 4, 2, 1)], z[1:6])
    L = E[0] + z[6] * E[1] + z[7] * E[2]
    T = H * L
    V = [T, H, *E]
    U = V[1:5]
    M = T + lc(U, z[15:19])
    A = H + lc(E[:3], z[19:22])
    B = lc(U, z[22:26])
    K = lc(U, z[26:30])
    k = z[30]
    beta = z[31]
    D = A * A - K * K
    C = M * A - B * K + z[44] * H * X
    F = M * M - B * B + k * D + z[14] * H * X + beta * C + lc(V, z[32:38])
    G = C + lc(V, z[38:44])
    Y = F * G + lc(V, z[8:14])
    if not jac:
        return Y
    Z = F + beta * G
    dM = 2 * M * G + A * Z
    dA = 2 * k * A * G + M * Z
    dB = -2 * B * G - K * Z
    dK = -2 * k * K * G - B * Z
    dT = dM + z[32] * G + z[38] * F + z[8]
    dH = (
        L * dT
        + z[15] * dM
        + dA
        + z[22] * dB
        + z[26] * dK
        + z[33] * G
        + z[39] * F
        + z[9]
        + X * (z[14] * G + z[44] * Z)
    )
    dL = H * dT
    cols = (
        [xmon[i] * dH for i in [5, 3, 4, 2, 1]]
        + [E[1] * dL, E[2] * dL]
        + V
        + [H * X * G]
    )
    cols.extend(
        [f * Q for f, ls in ((dM, U), (dA, E[:3]), (dB, U), (dK, U)) for Q in ls]
    )
    cols.extend([D * G, C * G])
    cols.extend([f * Q for f in [G, F] for Q in V])
    cols.append(H * X * Z)
    assert len(cols) == N
    return Y, cols


def vec(z):
    return Mat(N, 1, z)


def mv(z):
    return [row[0].mid() for row in z.tolist()]


def mat(J, k, v):
    return Mat(N, N, [J[j][stride * k + i] for i in range(43) for j in range(N)] + v)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def nodes():
    z = json.loads(
        Path(__file__).with_name("seven-circle-seed.json").read_text(), parse_float=str
    )
    return [(list(map(R, v)), list(map(R, n))) for v, n in z]


def plane(A, B, q, d):
    a, w = A
    b, v = B
    ll = dot(a, w)
    rr = dot(b, v)
    start = [((1 - q) * x + q * y).mid() for x, y in zip(a, b)]
    W = [(1 - q) * x + q * y for x, y in zip(w, v)]
    V = [d * (y - x) for x, y in zip(w, v)]
    return start, W, V, (1 - q) * ll + q * rr, d * (rr - ll)


Q = R(2)
zero = R(0)
one = R(1)


def proposal(p):
    x, n, _, l, _ = p
    for i in range(5):
        f, j = evaluate([None] + x)
        A = mat(j, 0, n)
        D = np.array(A.tolist(), float)
        C = np.linalg.inv(D)
        y = vec([f[k] for k in range(43)] + [dot(n, x) - l])
        # The inverse, regardless of its quality, is just a list of dyadic proposals.
        B = Mat(C.tolist())
        x = mv(vec(x) - B * y)
        if i >= 1 and max(abs(float(t[0])) for t in y.tolist()) < 1.0e-11:
            break
    for _ in range(5):
        f = evaluate([None] + x, False)
        y = vec([f[k] for k in range(43)] + [dot(n, x) - l])
        x = mv(vec(x) - B * y)
    return x, B


def sample(n):
    return [R(2 * j + 1) / (2 * n) for j in range(n)]


@cache
def grids(n):
    m = 9 * n + 1
    src = sample(n)
    dst = sample(m)
    dct = Mat(
        [[(x * j).cos_pi() * (1 if j == 0 else 2) / n for x in src] for j in range(n)]
    )
    ev = Mat([[(x * j).cos_pi() for j in range(n)] for x in dst])
    return [x.cos_pi() for x in src], [x.cos_pi() for x in dst], dct, ev * dct


def normcheck(A, k):
    return all(sum(abs(x) for x in row) < k for row in A.tolist())


def diagbound(A, S):
    return [sum(abs(t) for t in col) for col in zip(*A[S:])]


def positive_bound(d):
    # All signs replaced by plus, with a full unit of spare room per scalar.
    x = [None] + d
    H = 2 + sum(x[1:6])
    L = 1 + sum(x[6:8])
    T = H * L
    U = [H, 1, 1, 1]
    V = [T, *U, 1]
    M = T + dot(U, x[15:19])
    A = H + sum(x[19:22])
    B = dot(U, x[22:26])
    K = dot(U, x[26:30])
    C = M * A + B * K + x[44] * H
    F = (
        M * M
        + B * B
        + x[30] * (A * A + K * K)
        + x[14] * H
        + x[31] * C
        + dot(V, x[32:38])
    )
    G = C + dot(V, x[38:44])
    return F * G + dot(V, x[8:14])


def chebmul(a, b):
    # T_i T_j = (T_{i+j} + T_{|i-j|})/2
    out = [zero] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            z = u * v / 2
            out[i + j] += z
            out[abs(i - j)] += z
    return out


def product_ok(coeff):
    # Enclose the product of the two mark conditions before taking ranges.
    # This retains cancellation between the two corrections on long arcs.
    a, b, k = ([r[i] for r in coeff] for i in (13, 43, 29))
    s = chebmul(a, a)
    t = chebmul(k, chebmul(b, b))
    d = [(s[i] if i < len(s) else zero) - 4 * x for i, x in enumerate(t)]
    gap = abs(d[0]) - sum(abs(x) for x in d[1:])
    slope = abs(d[1]) - sum(i * i * abs(x) for i, x in enumerate(d) if i >= 2)
    return gap > Q ** (-75) or slope > Q ** (-19)


def ray_signs(coeff, ends, low, rad):
    assert positive_bound([abs(a) + b + 2 for a, b in zip(low, rad)]) < Q**32
    dlow = coeff[1]
    drad = [
        sum(j * j * abs(x) for j, x in enumerate(col) if j >= 2) for col in zip(*coeff)
    ]
    assert all(abs(a) + b < 16 for a, b in zip(dlow, drad))

    def box(c, b, eps):
        return c + R(0, b.abs_upper() + eps)

    def values(x):
        a, b, r = x[13], x[43], 2 * x[29].sqrt()
        return [a, b, a + r * b, a - r * b]

    y = [box(a, b, Q ** (-87)) for a, b in zip(low, rad)]
    v = [box(a, b, Q ** (-25)) for a, b in zip(dlow, drad)]
    assert y[29] > 0
    r = y[29].sqrt()
    ds = 2 * r * v[43] + v[29] * y[43] / r
    slopes = [v[13], v[43], v[13] + ds, v[13] - ds]
    regular = [
        not a.contains(0) or not b.contains(0) for a, b in zip(values(y), slopes)
    ]
    if not all(regular[:2]) or (not all(regular[2:]) and not product_ok(coeff)):
        return None
    pairs = []
    for endpoint in ends:
        q = values([x + R(0, Q ** (-87)) for x in endpoint])
        if any(t.contains(0) for t in q):
            return None
        pairs.append([1 if t > 0 else -1 for t in q])
    return pairs


def check(a, b, q, h, n=30):
    src, dst, C, L = grids(n)
    assert n == 30 and len(dst) == 271
    X = []
    Bs = []
    _, W, V, l, g = plane(a, b, q, h)
    assert sum(abs(x) for x in V) < 20
    for t in src:
        xp, B = proposal(plane(a, b, q + h * t, zero))
        if not normcheck(B, 2**16):
            return "preconditioner"
        X.append(xp)
        Bs.append(B)
    # Uniform candidate range, sign chamber and winding half-plane
    X = Mat(X)
    coeff = (C * X).tolist()
    low = coeff[0]
    rad = diagbound(coeff, 1)
    if not all(abs(x) + d < 11 for x, d in zip(low, rad)):
        return "box"
    if not low[0] - rad[0] > R(".45") or not low[29] - rad[29] > R(".28"):
        return "guards"
    if not dot(V, low) - g + sum(abs(dot(V, row)) for row in coeff[1:]) < -(Q ** (-42)):
        return "tangent"
    direction = [i for i in (13, 43) if abs(low[i]) - rad[i] > R("1e-7")]
    if not direction:
        return "angle"
    ix = direction[0]
    # Nominal endpoint approximations, indexed by the same affine constraints.
    ends = [
        [
            sum(((-1) ** (k * sign)) * row[i] for k, row in enumerate(coeff))
            for i in range(N)
        ]
        for sign in (1, 0)
    ]
    rays = ray_signs(coeff, ends, low, rad)
    if rays is None:
        return "rays"
    Z = L * X
    Z = Z.tolist()
    for t, x in zip(dst, Z):
        f = evaluate([None] + x, False)
        if not all(abs(f[i]) < Q ** (-127) for i in range(43)):
            return "residual"
        if not abs(dot(W, x) - l + t * (dot(V, x) - g)) < Q ** (-127):
            return "slice"
    # Preconditioner polynomial via a single matrix multiplication.
    Y = L * Mat([B.entries() for B in Bs])
    for j, (t, x) in enumerate(zip(dst, Z)):
        _, J = evaluate([None] + x)
        M = mat(J, 0, [u + t * v for u, v in zip(W, V)])
        A = Mat(N, N, [Y[j, k] for k in range(N * N)])
        if not normcheck(identity - A * M, Q ** (-14)):
            return "derivative"
    return ends, ix, 1 if low[ix] > 0 else -1, rays


def solve_edge(a, b, i, n=30, verbose=False):
    checked = []

    def rec(q, h, k):
        assert k < 10
        ans = check(a, b, q, h, n)
        if isinstance(ans, str):
            if verbose:
                print("split", i, q, h, ans, flush=True)
            rec(q - h / 2, h / 2, k + 1)
            rec(q + h / 2, h / 2, k + 1)
        else:
            checked.append((q, h, *ans))

    rec(R(".5"), R(".5"), 0)
    return checked


def dyadic(x):
    a = int((x.mid() * Q**100).floor().unique_fmpz())
    assert abs(x - a * Q ** (-100)) < Q ** (-99)
    return a


def certify(i):
    z = nodes()
    pieces = solve_edge(z[i], z[(i + 1) % len(z)], i)
    return [
        (i, dyadic(q), dyadic(h), [[dyadic(x) for x in w] for w in ends], ix, sgn, rays)
        for q, h, ends, ix, sgn, rays in pieces
    ]


def main(workers=1):
    n = len(nodes())
    out = []
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for i, res in enumerate(pool.map(certify, range(n))):
            assert res[0][1] - res[0][2] == 0 and res[-1][1] + res[-1][2] == 1 << 100
            for p, r in pairwise(res):
                assert p[1] + p[2] == r[1] - r[2]
            out.extend(res)
            if i % 20 == 0:
                print("edge", i, "parts", len(res), "verified", len(out), flush=True)
    # Enclose the initial join. This fixes the induced boundary orientation.
    x = [R(a) * Q ** (-100) + R(0, Q ** (-82)) for a in out[0][3][0]]
    assert mat(evaluate([None] + x)[1], 0, nodes()[0][1]).det() < 0
    print("oriented slice determinant negative at initial join")
    M = 0
    angle = []
    crossings = []
    for p, q in zip(out, out[1:] + out[:1]):
        m = max(abs(x - y) for x, y in zip(p[3][1], q[3][0], strict=True))
        M = max(M, m)
        if m > 256:
            print("bad join", p[0], q[0], m)
        assert m <= 256
        assert p[5] * p[3][0][p[4]] > 1 << 74 and p[5] * q[3][0][p[4]] > 1 << 74
        assert p[6][1] == q[6][0]
        for j, (a, b) in enumerate(zip(*p[6])):
            if a != b:
                assert sum(t != u for t, u in zip(*p[6])) == 1
                crossings.append((p[0], j, a))
        angle.append((p[3][0][13], p[3][0][43]))
    w = 0
    for (a, b), (c, d) in zip(angle, angle[1:] + angle[:1]):
        x = b - a
        y = d - c
        assert x and y
        if x * y < 0 and (a * d - b * c) * (y - x) > 0:
            w += 1 if x < 0 else -1
    print(
        "vertices",
        n,
        "closed intervals",
        len(out),
        "join units",
        M,
        "max split",
        max(Counter(x[0] for x in out).values()),
        flush=True,
    )
    print("axis and mark crossings", crossings, flush=True)
    assert Counter(q[1] for q in crossings) == Counter({0: 2, 1: 2, 2: 2, 3: 2})
    print("winding", w, flush=True)
    assert w == -1
    # The list gives, cyclically, (function, sign before crossing).
    assert [(x, y) for _, x, y in crossings] == [
        (i, s) for s in (1, -1) for i in (1, 2, 0, 3)
    ]
    print("PASS")
    return out


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
