"""Two-dimensional Arb verification for arbitrary R15, R14, R13.
Run python -B triple.py or pass the desired face numbers.
Adapted from SIX-EXTERIOR-15/cover.py. Keep assertions enabled.
"""

import sys
from pathlib import Path

from flint import arb, arb_mat, arb_series, ctx
from flint import arb_poly as Poly
from perturb import changes

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "SIX-EXTERIOR-15"))
from cover import HALF, Absolute, Bound, Dual, asum, covers, uppermax

if not __debug__:
    raise RuntimeError("Keep assertions enabled")
ctx.prec = 165
GRID = 65536
FACES = (-2, -1, 0, 1, 2)


def target(face, u, v):
    number, shift = face
    if number == 0:
        A, C, e = 4 * u - 2, 2 * v - 1, 1 + 0 * v
    else:
        one = 1 + 0 * u if number > 0 else -1 + 0 * u
        A, C = (one, 2 * u - 1) if abs(number) == 1 else (2 * u - 1, one)
        C = C * HALF * HALF
        e = v * (HALF**17)
    # A further constant change X -> 2^shift X for conditioning.
    r = arb(2) ** (-shift)
    return [A * r, C * (r**2), e * (r**17)]


def eqs(z, par, mode, half=HALF):
    G, J, U, V, f, L, d, K = z
    A, C, e = par
    g = 2 * d * f
    w = -2 * (J + d * V + f * U + L * g)
    b6 = 2 * d
    b5 = 2 * f
    b4 = d * d + 2 * L
    b3 = 2 * g + 2 * d * f
    b2 = 2 * U + 2 * L * d + f * f
    b1 = 2 * V + 2 * g * d + 2 * L * f
    b0 = 2 * G + 2 * U * d + 2 * f * g + L * L - K * half * half
    c = K * half * half
    p2 = -(2 * d * G + 2 * f * V + 2 * L * U + g * g + w * A - c * 2 * b6) * half
    p1 = -(2 * d * J + 2 * f * G + 2 * L * V + 2 * g * U + w * C - c * 2 * b5) * half
    p0 = (
        -(
            2 * d * p2
            + 2 * f * J
            + 2 * L * G
            + 2 * g * V
            + U * U
            - c * (2 * b4 + b6 * b6)
        )
        * half
    )
    f0 = 2 * (d * p1 + f * p2 + L * J + g * G + U * V) - c * 2 * (b3 + b6 * b5)
    f1 = (
        2 * (d * p0 + f * p1 + L * p2 + g * J + U * G)
        + V * V
        - c * (2 * (b2 + b6 * b4) + b5 * b5)
    )
    f2 = 2 * (f * p0 + L * p1 + g * p2 + U * J + V * G) - c * 2 * (
        b1 + b6 * b3 + b5 * b4
    )
    f3 = 2 * (g * p0 + U * p1 + V * p2 + G * J) - c * 2 * (b6 * b1 + b5 * b2 + b4 * b3)
    o = (
        2 * (L * p0 + g * p1 + U * p2 + V * J)
        + G * G
        - c * (2 * (b0 + b6 * b2 + b5 * b3) + b4 * b4)
    )
    o6 = (
        2 * (U * p0 + V * p1 + G * p2)
        + J * J
        - c * (2 * (b6 * b0 + b5 * b1 + b4 * b2) + b3 * b3)
    )
    o5 = 2 * (V * p0 + G * p1 + J * p2) - c * 2 * (b5 * b0 + b4 * b1 + b3 * b2)
    o3 = 2 * (J * p0 + p1 * p2) - c * 2 * (b3 * b0 + b2 * b1)
    p = U - f * f + d**3 - 2 * d * L
    v = V - d * d * f - 2 * f * L
    h = J - f**3 + 2 * d**3 * f - 6 * d * f * L
    k = h - 3 * f * p - 3 * d * v
    j6, j5, j3 = o6 - 2 * d * o, o5 - 2 * f * o, o3 - 6 * d * f * o
    return [
        f0,
        f1,
        f2,
        f3,
        2 * v * j6 - o * k,
        p * j5 - v * j6,
        p * j3 - h * j6 if mode == "s" else v * j3 - h * j5,
        w * K - e,
    ], [p if mode == "s" else v, w]


def evaluate(z, par, j):
    X = [Dual(t, [int(i == h) for h in range(8)]) for i, t in enumerate(z)]
    r, g = eqs(X, par, j, HALF)
    return [a.x for a in r], [a.v for a in r], [a.x for a in g]


def predictor(j, face, box, seed, n, L):
    u, v, h, k = box
    par = target(face, u, v)
    z = [arb(x) for x in seed]
    for _ in range(4):
        f, J, _g = evaluate(z, par, j)
        mat = arb_mat(J).inv().mid()
        delta = (mat * arb_mat([[x] for x in f])).entries()
        z = [(x - y).mid() for x, y in zip(z, delta)]
    p = [Poly([a]) for a in z]
    X = Poly([u]) + Poly([h]).left_shift(L + 1)
    Y = Poly([v]) + Poly([k]).left_shift(L)
    params = target(face, X, Y)
    old = ctx.cap
    try:
        for r in range(1, n + 1):
            ctx.cap = (r + 1) * L
            f, _g = eqs(
                [arb_series(t) for t in p], [arb_series(t) for t in params], j, HALF
            )
            delta = mat * arb_mat([[b[r * L + i] for i in range(r + 1)] for b in f])
            for i in range(8):
                for h0 in range(r + 1):
                    p[i][r * L + h0] = -delta[i, h0].mid()
    finally:
        ctx.cap = old
    return p, params


def preconditioner(J, m, L):
    mats = {}
    inv = {}
    for r in range(m + 1):
        for i in range(r + 1):
            j = r - i
            k = r * L + i
            mats[i, j] = arb_mat([[f.p[k] for f in row] for row in J])
            if not r:
                inv[0, 0] = mats[0, 0].inv().mid()
                continue
            v = sum(
                (
                    inv[a, b] * mats[i - a, j - b]
                    for a in range(i + 1)
                    for b in range(j + 1)
                    if a + b < r
                ),
                arb_mat(8, 8),
            )
            inv[i, j] = (-v * inv[0, 0]).mid()
    B = [[Poly() for _ in range(8)] for _ in range(8)]
    for (r, s), a in inv.items():
        for i, row in enumerate(B):
            for h, e in enumerate(row):
                e[(r + s) * L + r] = a[i, h]
    return B


def residual(B, X):
    out = []
    for i, row in enumerate(B):
        norm = [asum(a) for a in row]
        e = []
        for j, col in enumerate(X):
            p = sum((a * b.p for a, b in zip(row, col)), Poly())
            if j == i:
                p = p - 1
            e.append(asum(p) + sum(x * b.err for x, b in zip(norm, col)))
        out.append((sum(e[:8]), e[8], norm))
    return out


def test(j, face, box, seed, n, m=5):
    assert 2 <= m <= n
    L = 2 * n + 1
    p, params = predictor(j, face, box, seed, n, L)
    Bound.cutoff = (n + 1) * L
    f, J, g = evaluate([Bound(z) for z in p], [Bound(t) for t in params], j)
    B = preconditioner(J, m, L)
    res = residual(B, list(zip(*J)) + [f])
    delta, guard_change = changes(
        [asum(x) for x in p], [asum(x) for x in params], j, face[1], 25
    )
    error = uppermax(
        [r + sum(a * b for a, b in zip(norm, delta, strict=True)) for _, r, norm in res]
    )
    radius = 3 * error + arb("1e-38")
    z = [Absolute(Poly([asum(a) + radius, 1])) for a in p]
    fh, gh = eqs(z, [Absolute(asum(a)) for a in params], j, HALF)
    hbounds = [2 * w.p[2] for w in fh]
    q = uppermax(
        [d + radius * sum(a * b for a, b in zip(x, hbounds)) for d, _, x in res]
    )
    guards = [
        2 * abs(h.p[0]) - h.full() - radius * s.p[1] - change
        for h, s, change in zip(g, gh, guard_change, strict=True)
    ]
    guards.append(g[-1].p[0])
    gap = min(x.lower() for x in guards)
    return q, radius, gap


def accepts(report):
    q, radius, gap = report
    return q < arb("0.6") and radius < arb("0.005") and gap > 0


def load():
    data = []
    for line in (HERE / "triple.txt").read_text(encoding="ascii").splitlines():
        face, i, j, h, k, mode, n, shift, *seed = line.split()
        face, n, shift = int(face), int(n), int(shift)
        assert -4 <= shift <= 10
        assert face in FACES and mode in ("s", "v") and 5 <= n <= 14
        assert len(seed) == 8 and all(arb(x).is_finite() for x in seed)
        data.append((face, tuple(map(int, (i, j, h, k))), mode, n, shift, seed))
    return data


def replay(faces=FACES):
    rows = load()
    for face in faces:
        assert face in FACES
        sub = [row for row in rows if row[0] == face]
        covers([row[1] for row in sub])
        results = []
        for _, box, mode, n, shift, seed in sub:
            rep = test(mode, (face, shift), [arb(x) / GRID for x in box], seed, n)
            assert all(x.is_finite() for x in rep) and accepts(rep), (face, box, rep)
            results.append(rep)
        q, r, g = zip(*results)
        print(
            "face",
            face,
            "boxes",
            len(sub),
            "max q",
            max(q).upper(),
            "max radius",
            max(r).upper(),
            "min guard",
            min(g).lower(),
            flush=True,
        )


if __name__ == "__main__":
    replay(tuple(map(int, sys.argv[1:])) or FACES)
