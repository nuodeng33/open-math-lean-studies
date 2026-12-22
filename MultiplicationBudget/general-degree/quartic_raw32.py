"""Check the 52 proposed center inverses in all 27 nilpotent chart slots."""

import json
from pathlib import Path

from flint import arb, arb_mat, arb_poly, ctx

from quartic_lines32 import line, refine

ctx.prec = 180
if not __debug__:
    raise RuntimeError("Enable assertions.")
rows = json.loads(
    Path(__file__).with_name("quartic-lines32.json").read_text(encoding="ascii")
)
assert len(rows) == 52
kept = [i for i in range(31) if i not in (0, 1, 2, 4)]


def vec(v):
    return [v.get(i, 0) for i in range(33)]


def add(a, b):
    return [u + v for u, v in zip(a, b)]


def scale(a, z):
    return [u * z for u in a]


def mul(a, b):
    c = [0] * 33
    for i in range(33):
        if a[i] == 0:
            continue
        for j in range(33 - i):
            if i % 4 + j % 4 < 4 and b[j] != 0:
                c[i + j] += a[i] * b[j]
    return c


def div(a, b, n):
    q = [0] * 33
    r = a.copy()
    for i in reversed(range(33 - n)):
        if r[i + n] != 0:
            q[i] = r[i + n]
            for j in range(n):
                if i % 4 + j % 4 < 4:
                    r[i + j] -= q[i] * b[j]
            r[i + n] = 0
    return q, r


dslots = [4, 0, 1, 5, 2, 6, 3]
mslots = [8, 4, 0, 1, 5, 9, 2, 6, 10, 3]
eslots = [0, 1, 2, 4]


def start(x, p):
    a, b, c, d, e, i, j, k, l, m, n, v, w, g, r = x
    Y = vec({32: 1, 27: 3, 23: p[0], 19: p[1], 15: p[2], 11: p[3], 7: p[4], 3: p[5]})
    P = vec(
        {
            12: 1,
            8: a,
            4: b,
            0: c,
            1: i,
            5: j,
            9: -k / 2,
            2: l,
            6: m,
            10: -n / 2,
            3: r,
            7: g - 3 * k * n,
        }
    )
    D = vec({8: 1, 4: d, 0: e, 1: v, 5: k, 2: w, 6: n, 3: g})
    J, R = div(Y, P, 12)
    K, V = div(J, D, 8)
    q = a + d / 2
    N = scale(add(P, scale(K, -1)), arb("0.5"))
    M = add(P, scale(N, -1))
    U = add(N, scale(D, -q))
    return [D[i] for i in dslots] + [M[i] for i in mslots] + [q] + [
        U[i] for i in eslots
    ] + [V[i] for i in eslots] + [R[8]], [Y[i] for i in kept]


def raw(x):
    D = vec(dict(zip(dslots, x[:7])))
    D[8] = 1
    M = vec(dict(zip(mslots, x[7:17])))
    M[12] = 1
    M[7] = D[3] + D[6] * M[9] + D[5] * M[10] - 2 * D[5] * D[6]
    U = vec(dict(zip(eslots, x[18:22])))
    N = add(scale(D, x[17]), U)
    V = vec(dict(zip(eslots, x[22:26])))
    a = add(add(mul(M, M), scale(mul(N, N), -1)), vec({0: x[26]}))
    Y = add(mul(a, D), mul(V, add(M, N)))
    return [Y[i] for i in kept]


def check(a, b, u, v, l, r, record):
    p = [z[0] for z in line(a, b, arb(l + r) / 2**17, 0, u, v)]
    x = refine([arb(i) / 10**14 for i in record], p)
    xx, Y = start(x, p)
    res = raw(xx)
    assert all(abs(v - w) < arb(2) ** -105 for v, w in zip(res, Y))
    J = []
    for k in range(27):
        a0 = raw([arb_poly([val, int(i == k)]) for i, val in enumerate(xx)])
        J.append([q[1] for q in a0])
    assert 0 not in arb_mat(J).det()


for row in rows:
    check(*row)
print(
    "all",
    len(rows),
    "direct nilpotent 27-row substitutions and derivative determinants passed",
)
