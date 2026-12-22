"""Certify two real circles at six products with two scalar corrections.

The correction variables are z[14] on H*X in the fifth register and
z[32] on L*X in the other final operand. The full Y has degree 32.
"""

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

ctx.prec = 220
N = 32
xmon = [P([0] * i + [1]) for i in range(33)]
X = xmon[1]
E = [xmon[i] for i in (4, 2, 1, 0)]
identity = Mat([[int(i == j) for j in range(N)] for i in range(N)])


def lc(v, z):
    return sum((a * b for a, b in zip(v, z, strict=True)), P([]))


def evaluate(z, jac=True):
    H = xmon[8] + z[0] * xmon[6] + lc([xmon[i] for i in (5, 3, 4, 2, 1)], z[1:6])
    L = E[0] + z[6] * E[1] + z[7] * E[2]
    T = H * L
    V = [T, H, *E]
    U = V[1:5]
    M = T + lc(U, z[15:19])
    A = H + lc(E[:3], z[19:22])
    F = M * A + lc(V[:5], z[22:27]) + z[14] * H * X
    G = T + lc(V[1:], z[27:32]) + z[32] * L * X
    Y = F * G + lc(V, z[8:14])
    assert Y.degree() == 32 and Y[32] == 1 and Y[31] == 0
    if not jac:
        return Y
    dT = (A + z[22]) * G + F + z[8]
    dH = L * dT + (z[15] * A + M + z[23] + z[14] * X) * G + z[27] * F + z[9]
    dL = H * dT + z[32] * X * F
    cols = (
        [xmon[i] * dH for i in (5, 3, 4, 2, 1)]
        + [E[1] * dL, E[2] * dL]
        + V
        + [H * X * G]
    )
    cols.extend([f * A * G for f in U])
    cols.extend([f * M * G for f in E[:3]])
    cols.extend([f * G for f in V[:5]])
    cols.extend([f * F for f in V[1:]])
    cols.append(L * X * F)
    assert len(cols) == N and all(f.degree() < 31 for f in cols)
    return Y, cols


def vec(z):
    return Mat(N, 1, z)


def mv(z):
    return [row[0].mid() for row in z.tolist()]


def mat(J, v):
    return Mat(N, N, [J[j][i] for i in range(31) for j in range(N)] + v)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


@cache
def nodes(U):
    z = json.loads(
        Path(__file__).with_name(f"six-circle-{U:+}.json").read_text(), parse_float=str
    )
    return [([R(i) / 10**14 for i in v], [R(i) / 10**7 for i in n]) for v, n in z]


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


def proposal(U, p):
    x, n, _, l, _ = p
    for i in range(5):
        f, j = evaluate([U] + x)
        A = mat(j, n)
        D = np.array(A.tolist(), float)
        C = np.linalg.inv(D)
        y = vec([f[k] for k in range(31)] + [dot(n, x) - l])
        # The inverse, regardless of its quality, is just a list of dyadic proposals.
        B = Mat(C.tolist())
        x = mv(vec(x) - B * y)
        if i >= 1 and max(abs(float(t[0])) for t in y.tolist()) < 1.0e-11:
            break
    for _ in range(5):
        f = evaluate([U] + x, False)
        y = vec([f[k] for k in range(31)] + [dot(n, x) - l])
        x = mv(vec(x) - B * y)
    B = mat(evaluate([U] + x)[1], n).inv().mid()
    return x, B


def sample(n):
    return [R(2 * j + 1) / (2 * n) for j in range(n)]


@cache
def grids(n):
    m = 5 * n + 1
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


def check(U, a, b, q, h, n=30):
    src, dst, C, L = grids(n)
    assert len(dst) == 151
    X = []
    Bs = []
    _, W, V, l, g = plane(a, b, q, h)
    assert n == 30 and sum(abs(x) for x in V) < 20
    for t in src:
        xp, B = proposal(U, plane(a, b, q + h * t, zero))
        if not normcheck(B, 2**22):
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
    if not -low[0] - rad[0] > R(".0001"):
        return "guards"
    if not dot(V, low) - g + sum(abs(dot(V, row)) for row in coeff[1:]) < -(Q ** (-42)):
        return "tangent"
    direction = [i for i in (13, 31) if abs(low[i]) - rad[i] > R("1e-7")]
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
    rho = Q ** (-84)
    for col in zip(*coeff):
        if not sum(j * j * abs(x) for j, x in enumerate(col)) < 16:
            return "speed"
    # Verify simple intersections with each coordinate axis.
    for i in (13, 31):
        if not abs(low[i]) - rad[i] > rho:
            slope = abs(coeff[1][i]) - sum(
                j * j * abs(c[i]) for j, c in enumerate(coeff) if j > 1
            )
            if not slope > Q ** (-22):
                return "slope"
        if any(not abs(p[i]) > rho for p in ends):
            return "endpoint"
    Z = L * X
    Z = Z.tolist()
    for t, x in zip(dst, Z):
        f = evaluate([U] + x, False)
        if not all(abs(f[i]) < Q ** (-134) for i in range(31)):
            return "residual"
        if not abs(dot(W, x) - l + t * (dot(V, x) - g)) < Q ** (-134):
            return "slice"
    # Preconditioner polynomial via a single matrix multiplication.
    Y = L * Mat([B.entries() for B in Bs])
    for j, (t, x) in enumerate(zip(dst, Z)):
        _, J = evaluate([U] + x)
        M = mat(J, [u + t * v for u, v in zip(W, V)])
        A = Mat(N, N, [Y[j, k] for k in range(N * N)])
        if not normcheck(identity - A * M, Q ** (-14)):
            return "derivative"
    return ends, ix, 1 if low[ix] > 0 else -1


def solve_edge(U, a, b, i, n=30, verbose=False):
    checked = []

    def rec(q, h, k):
        assert k < 12, (U, i, str(q), str(h))
        ans = check(U, a, b, q, h, n)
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


def certify(tag):
    U, i = tag
    z = nodes(U)
    pieces = solve_edge(U, z[i], z[(i + 1) % len(z)], i)
    return [
        (i, dyadic(q), dyadic(h), [[dyadic(x) for x in w] for w in ends], ix, sgn)
        for q, h, ends, ix, sgn in pieces
    ]


def main(U, workers=1):
    n = len(nodes(U))
    out = []
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for i, res in enumerate(pool.map(certify, [(U, i) for i in range(n)])):
            assert res[0][1] - res[0][2] == 0 and res[-1][1] + res[-1][2] == 1 << 100
            for p, r in pairwise(res):
                assert p[1] + p[2] == r[1] - r[2]
            out.extend(res)
            if i % 20 == 0:
                print("edge", i, "parts", len(res), "verified", len(out), flush=True)
    # The initial moving slice fixes the orientation.  Its derivative
    # stays nonsingular by the contraction check at all parameters.
    z = nodes(U)
    # Replacing x by the shared endpoint dyadic vector and enlarging by
    # 2^-82 covers the root for every perturbation in the proof.
    x = [R(a) * Q ** (-100) + R(0, Q ** (-82)) for a in out[0][3][0]]
    assert mat(evaluate([U] + x)[1], z[0][1]).det() < 0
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
        for j in (13, 31):
            if p[3][0][j] * q[3][0][j] < 0:
                crossings.append((p[0], j + 1, 1 if p[3][0][j] > 0 else -1))
        angle.append((p[3][0][13], p[3][0][31]))
    w = 0
    for (a, b), (c, d) in zip(angle, angle[1:] + angle[:1]):
        x = b - a
        y = d - c
        assert x and y
        if x * y < 0 and (a * d - b * c) * (y - x) > 0:
            w += 1 if x < 0 else -1
    print(
        "u",
        U,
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
    print("axis crossings", crossings, flush=True)
    assert [(axis, sgn) for _, axis, sgn in crossings] == [
        (14, 1),
        (32, 1),
        (14, -1),
        (32, -1),
    ]
    print("winding", w, flush=True)
    assert w == 1
    print("oriented slice determinant negative at initial join")
    print("PASS")
    return out


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for sign in (1, -1):
        main(sign, int(sys.argv[1]) if len(sys.argv) > 1 else 1)
