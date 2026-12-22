"""Original degree-44 map in the formal basis t^j U^i, U^4=0."""

import json
from pathlib import Path

from flint import arb, arb_mat, arb_poly, ctx


def system(x, ret=False):
    one = arb(1)
    k, h, j, n, i, v, g, l, a, r, s = x[:11]

    def mul(A, B, lim):
        z = [0] * (lim + 1)
        for ii, u in enumerate(A):
            if isinstance(u, int) and u == 0:
                continue
            for jj, t in enumerate(B[: lim + 1 - ii]):
                if ii % 4 + jj % 4 < 4 and not (isinstance(t, int) and t == 0):
                    z[ii + jj] += u * t
        return z

    T = [0] * 13
    T[12] = 1
    T[9] = h
    T[5] = j
    T[10] = i
    T[6] = v
    T[7] = g + n * h + k * i - 2 * k * n
    T[3] = l
    D = [0] * 13
    D[8] = 1
    D[5] = k
    D[6] = n
    D[3] = g

    def pair(coords):
        u, P, B, L, M1, K1, M2, K2, h3, h2, h1, h0, u1, u2 = coords
        delta = u * u - 4 * P
        X = [2 * t + u * d for t, d in zip(T, D)]
        X[4] += B
        X[1] += M1
        X[2] += M2
        Z = D.copy()
        Z[4] += L
        Z[1] += K1
        Z[2] += K2
        xy = mul(X, X, 24)
        zz = mul(Z, Z, 24)
        f0 = [(y0 - delta * z0) * (one / 4) for y0, z0 in zip(xy, zz)]
        for ii in range(13):
            f0[ii] += h3 * T[ii] + h2 * D[ii]
        f0[0] += h0
        f0[4] += h1
        f0[1] += u1
        f0[2] += u2
        return f0

    p1, p2 = pair(x[11:25]), pair(x[25:])
    de = x[11] - x[25]
    G = [(u - v) for u, v in zip(p1, p2)]
    F = [de * u - (a + x[11]) * v for u, v in zip(p1, G)]
    Y = mul(F, G, 44)
    for ii in range(13):
        Y[ii] += de * de * (r * T[ii] + s * D[ii])
    if ret:
        return Y
    return [Y[i] for i in range(3, 43) if i != 4]


def features(x):
    k, h, _j, n, i, _v, g = x[:7]
    return [
        x[11] - x[25],
        x[11] ** 2 - 4 * x[12],
        x[25] ** 2 - 4 * x[26],
        g - n * (h - k) - k * (i - n) + 2 * (h - k) * (i - n),
    ]


def rows(x, w):
    c = (x[11] - x[25]) * (x[11] - x[25])
    return [q - c * u for q, u in zip(system(x), w, strict=True)]


def jac(x, w):
    a = []
    for i in range(39):
        out = rows([arb_poly([v, int(i == j)]) for j, v in enumerate(x)], w)
        a.append([p[1] for p in out])
    return arb_mat([[r] for r in rows(x, w)]), arb_mat(a).transpose()


def norm(M):
    return max(sum(abs(x) for x in row).upper() for row in M.tolist())


def refine(x, w):
    for _ in range(4):
        f, J = jac(x, w)
        x = [(a - b).mid() for a, b in zip(x, (J.inv() * f).entries(), strict=True)]
    return x


def test(x, w):
    q = refine(x, w)
    f, J = jac(q, w)
    B = J.inv().mid()
    assert 0 not in B.det()
    r = arb(2) ** -80
    box = [x + arb(0, r) for x in q]
    _, A = jac(box, w)
    I = arb_mat([[int(i == j) for j in range(39)] for i in range(39)])
    score = norm(B * f) / r + norm(I - B * A)
    d, a, b, g = features(box)
    guard = min([abs(v).lower() for v in [d, a, b, g, box[0]]])
    assert a > 0 and b > 0 and guard > 0 and score < 1
    return score, guard


def run():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    ctx.prec = 180
    data = json.loads(
        Path(__file__).with_name("quartic-axis44.json").read_text(encoding="ascii")
    )
    assert [(j, b) for j, b, *x in data] == [(j, b) for j in range(9) for b in (-1, 1)]
    for j, b, *x in data:
        w = [4 * int(i == 39) + b * int(i == 4 * j + 3) for i in range(3, 43) if i != 4]
        score, guard = test([arb(v) / 10**14 for v in x], w)
        print(j, b, score.str(6), guard.str(6), flush=True)
    print("All 18 signed axes passed in the original 39 rows.")


if __name__ == "__main__":
    run()
