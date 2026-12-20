"""Verification for LP-INFINITY.md, using Python 3.10+ and f_infinity.py.

Source: t, Q, (a or sigma), j, U, V, g, N3, n1, n2, r, s, z0..6, S8.
The additional high parameters are S14,S13,S12,S11,S10,S9,S7.
"""

from itertools import pairwise
from random import Random

import f_infinity as lib
from f_infinity import (
    OUT,
    I,
    Jet,
    W,
    det,
    dot,
    dual_values,
    eliminate,
    frobenius,
    gcd,
    interpolate,
    kernel,
    mul,
    plus,
    square,
    transpose,
    trim,
)

if not __debug__:
    raise RuntimeError("Keep assertions enabled")

P = 1031
assert all(P % i for i in range(2, 33))
assert (3 * 224**2 - 2) % P == (44**2 + 3 * 44 - 6) % P == 0
NAMES = ("L", "P1", "P2")


def lpchart(src, which, high=(0,) * 7, direction=(0,) * 20):
    variables = [
        Jet(v, [int(i == j) for j in range(20)], h)
        for i, (v, h) in enumerate(zip(src, direction))
    ]
    t, Q, coef, j, U, V, g, n3, n1, n2, r, s, *tail = variables
    z, s8 = (tail[:7], tail[7])
    x, y, z12, c, z10, z9, z7 = high
    S = {
        **dict(enumerate(z)),
        7: z7,
        8: s8,
        9: z9,
        10: z10,
        11: c,
        12: z12,
        13: y,
        14: x,
        16: 1,
    }
    assert not t.x and Q.x and (which == 0 or j.x)
    if which == 0:
        # b=1/t. Scaled p,w,R,k are t*p,t*v,t^2*L,t^2*k.
        a = coef
        d = x - a
        f = t * y - 1
        G = t * (c - a * y) + 2 * a - x
        b6 = x - 2 * a
        b5 = t * y - 2
        b3 = t * (c - 2 * a * y) + 6 * a - 2 * x
        mu = z12 - a * d
        H6 = t * t * (z10 - d * mu) - f
        H5 = t * z9 - a * G - f * mu
        H3 = t * t * t * z7 - t * t * (G * mu + a * H5) - H6
        p = t * (U - j * b6) - Q * H6
        w = t * V - t * Q * H5 - j * b5
        R = t * t * n3 - Q * H3 - t * j * b3
        k = R - (t * y - 3) * p - t * (x - 3 * a) * w
        D = {
            8: 2 * t * t * p * w,
            6: 2 * t * t * p * w * b6 + t * p * k,
            5: 2 * t * p * w * b5 + t * w * k,
            3: 2 * t * p * w * b3 + R * k,
        }
        q = t * Q
        N = {
            12: q,
            10: q * d,
            9: Q * f,
            8: j,
            7: Q * G,
            6: U,
            5: V,
            4: g,
            3: n3,
            2: n2,
            1: n1,
        }
    else:
        # ts, tx and ty stand for t^i, t^(i-1) and t^(2-i).
        sigma = coef
        root = 224 if which == 1 else 44
        H0 = root * Q / j if which == 1 else root * j / Q
        one = Jet(1)
        ts = t if which == 1 else t * t
        tx = one if which == 1 else t
        ty = t if which == 1 else one

        def scaled(H):
            d = t * x - 1
            f = ts * y - H
            G = t * ts * c - y * ts - H * x * t + 2 * H
            b6 = t * x - 2
            b5 = ts * y - 2 * H
            b3 = t * ts * c - 2 * ts * y - 2 * H * x * t + 6 * H
            mu = t * t * z12 - d
            H6 = ts * t * t * z10 - H * f * ty - d * mu * tx
            H5 = ts * ts * t * z9 - tx * (G + f * mu)
            H3 = ts * ts * t * t * z7 - tx * G * mu - H5 - H * H6
            p = t * U - Q / H * H6 - j * b6
            w = ts * V - Q / H * H5 - j * b5
            R = ts * t * n3 - Q / H * H3 - j * b3
            k = R - (ts * y - 3 * H) * p - (t * x - 3) * w
            d8 = 2 * ts * p * w
            d6 = tx * p * (2 * w * b6 + k)
            d5 = w * (2 * p * b5 + k)
            d3 = 2 * p * w * b3 + R * k
            return (d3 - sigma * t * d5, d8, d6, d5, d, f, G)

        # Solve the implicit equation on jets through order two.
        # The constant derivative is a unit. Each step gains one order.
        H = H0
        den = (scaled(Jet(H.x, slope=1))[0].slope - scaled(Jet(H.x))[0].slope) % P
        for _ in range(2):
            H = H - scaled(H)[0] / den
        err, d8, d6, d5, d, f, G = scaled(H)
        assert not err.x and not err.slope and not any(err.grad) and not any(err.mixed)
        D = {8: d8 / d5, 6: d6 / d5, 5: 1, 3: sigma}
        q = ts * t * Q / H
        N = {
            12: q,
            10: ts * Q / H * d,
            9: t * Q / H * f,
            8: j,
            7: Q / H * G,
            6: U,
            5: V,
            4: g,
            3: n3,
            2: n2,
            1: n1,
        }
    # Positive part of N^2/S by monic division.
    K = q * q
    B = {}
    for i in reversed(range(9)):
        B[i] = square(N, 16 + i) - sum(
            S[16 + i - h] * B[h] for h in range(i + 1, 9) if 16 + i - h in S
        )
    M = S.copy()
    for i in W:
        M[i] = M.get(i, 0) + B[i] / 2
    M[0] -= K * K / 8

    def output(i):
        return square(M, i) - square(N, i) + r * N.get(i, 0) + s * D.get(i, 0)

    Y = {i: output(i) for i in OUT}
    F = z + [Y[i] - square(S, i) for i in I] + [Y[15] - square(S, 15)]
    return (F, [Y[i] for i in OUT], t.grad)


def conormals(src, which):
    F, Y, dt = lpchart(src, which)
    assert src[11] and src[19] == 0
    assert not det([out.grad[:19] for out in F])
    jac = [out.grad for out in Y]
    u = kernel(jac)
    mu = kernel(transpose(jac))
    ix = next((i for i, u0 in enumerate(mu) if u0))
    mu = [v * pow(mu[ix], -1, P) % P for v in mu]
    jets = lpchart(src, which, direction=u)[1]
    assert all(out.slope == 0 for out in jets)
    curvature = dot(mu, jets).mixed
    assert dot(dt, u) % P and curvature[10] and dot(curvature, u) % P
    c = dot(curvature, u) * pow(dot(dt, u), -1, P) % P
    rhs = plus(curvature, dt, -c)
    augmented = [row[:ix] + row[ix + 1 :] + [x] for row, x in zip(transpose(jac), rhs)]
    sol, pivots, _ = eliminate(augmented)
    assert pivots == list(range(19))
    nu = [row[-1] for row in sol[:19]]
    nu.insert(ix, 0)
    assert any(nu)
    assert [dot(nu, row) % P for row in transpose(jac)] == rhs
    return ([out.x for out in Y], mu, nu, curvature[10])


LINES = [
    (
        [
            0,
            806,
            33,
            18,
            675,
            891,
            619,
            793,
            959,
            612,
            80,
            762,
            417,
            173,
            25,
            114,
            938,
            957,
            822,
            0,
        ],
        [100, 119, 459, 658, 488, 978, 799, 183, 446],
        [529, 492, 583, 571, 654],
    ),
    (
        [
            0,
            617,
            528,
            860,
            183,
            416,
            924,
            917,
            698,
            318,
            830,
            154,
            438,
            671,
            586,
            58,
            192,
            697,
            138,
            0,
        ],
        [248, 836, 453, 681, 455, 337, 331, 680, 213],
        [884, 689, 76],
    ),
    (
        [
            0,
            474,
            490,
            950,
            684,
            528,
            244,
            224,
            980,
            934,
            690,
            168,
            971,
            553,
            414,
            191,
            735,
            629,
            526,
            0,
        ],
        [150, 646, 983, 312, 285, 939, 876, 12, 785],
        [359, 55, 897],
    ),
]
CRITICAL = [
    [
        0,
        845,
        760,
        147,
        123,
        964,
        887,
        714,
        787,
        965,
        333,
        1003,
        282,
        884,
        373,
        1025,
        239,
        861,
        329,
        0,
    ],
    [
        0,
        655,
        990,
        359,
        964,
        332,
        580,
        512,
        542,
        588,
        127,
        970,
        515,
        613,
        868,
        511,
        810,
        440,
        11,
        0,
    ],
    [
        0,
        388,
        311,
        116,
        220,
        777,
        86,
        109,
        269,
        792,
        423,
        970,
        882,
        302,
        812,
        625,
        793,
        194,
        816,
        0,
    ],
]


def jac19(src, which, high=(0,) * 7):
    F = lpchart(src, which, high)[0]
    return det([v.grad[:19] for v in F])


def check_line(which):
    start, delta, f = LINES[which]
    step = [0] * 10 + delta + [0]
    vals = [jac19(plus(start, step, t), which) for t in range(6)]
    assert interpolate(vals, 4) == (mul(f, [start[11], step[11]]) if which else f)
    n = 2 if which else 4
    assert len(f) == n + 1
    x = [0, 1]
    for i in range(1, n + 1):
        x = frobenius(x, f)
        if 2 * i == n:
            h = x + [0] * (n - len(x))
            h[1] = (h[1] - 1) % P
            assert gcd(f, trim(h)) == [1]
    assert x == [0, 1]
    print(NAMES[which], "irreducible specialization", f)


def check_critical(which):
    src = CRITICAL[which]
    y, mu, nu, dr = conormals(src, which)
    # dual_values uses z0..6 at positions 11..17, S8 at position 19.
    shifted = [0] * 11 + src[12:19] + [0, src[19]]
    vals = [dual_values(shifted, y, plus(mu, nu, t)) for t in range(19)]
    a, b, d = [interpolate(row, n) for row, n in zip(transpose(vals), (9, 16, 8))]
    assert len(a) == 10 and len(b) == 17 and d[0]
    assert gcd(a, b) == [0] * (2 + which) + [1]
    print(
        NAMES[which],
        "critical derivative in r",
        dr,
        "Hankel",
        d[0],
        "degrees 9 and 16, gcd exponent",
        2 + which,
    )


def check_pure():
    # At s=0 remove t, sigma and s. Add the pure X^3 translation.
    src = [
        0,
        518,
        981,
        826,
        146,
        52,
        866,
        195,
        623,
        543,
        845,
        0,
        376,
        198,
        351,
        623,
        223,
        458,
        837,
        0,
    ]
    Y = lpchart(src, 1)[1]
    jac = transpose([a.grad for a in Y])
    rows = [row for i, row in enumerate(jac) if i not in (0, 2, 11)]
    rows.append([1] + [0] * 19)
    mat, pivots, _ = eliminate(rows)
    assert len(pivots) == 18
    pencil = []
    for col in range(20):
        if col not in pivots:
            v = [int(i == col) for i in range(20)]
            for i, p in enumerate(pivots):
                v[p] = -mat[i][col] % P
            assert not any(dot(row, v) % P for row in rows)
            pencil.append(v)

    def pair(t):
        lam = dict(zip(OUT, plus(pencil[0], pencil[1], t)))
        A = [[lam.get(i + j, 0) for i in W] for j in W]
        rhs = [1] + [0] * 7
        c = [
            det([row[:i] + [b] + row[i + 1 :] for row, b in zip(A, rhs)])
            for i in range(8)
        ]
        return det(A), (2 * c[-1] * c[3] - 3 * c[6] * c[5]) % P

    a, b = [
        interpolate(row, n)
        for row, n in zip(transpose([pair(t) for t in range(17)]), (8, 14))
    ]
    assert len(a) == 9 and len(b) == 15 and gcd(a, b) == [1]
    print("Pure X^3 family, rank 18, degrees 8 and 14, gcd 1")


def newton(nodes, values, degree):
    coeffs = [0] * (degree + 1)
    basis = [1]
    v = list(values)
    for j in range(degree + 1):
        for i, c in enumerate(basis):
            coeffs[i] = (coeffs[i] + c * v[0]) % P
        v = [
            (y - x) * pow(nodes[k + j + 1] - nodes[k], -1, P) % P
            for k, (x, y) in enumerate(pairwise(v))
        ]
        basis = mul(basis, [-nodes[j], 1])
    assert not any(v)
    return trim(coeffs)


def check_content(which, rng):
    # The two curves agree on the base, and differ only in r,s,z0..6.
    weights = [-3, 7, 2] if not which else [-2, 9, 2]
    weights += [8, 10, 11, 12, 13, 15, 14, 16, 27 if which else 15]
    weights += [16, 15, 14, 13, 12, 11, 10, 8, 2, 3, 4, 5, 6, 7, 9]
    degree = (123, 135, 108)[which]

    def vector(n):
        return [rng.randrange(1, P) for _ in range(n)]

    a, b = vector(27), vector(27)
    lines = [(vector(9), vector(9)) for _ in range(2)]
    nodes, columns = [], [[], []]
    for t in range(P):
        u = [0] + [
            (x + y * pow(t, k, P)) % P for x, y, k in zip(a[1:], b[1:], weights[1:])
        ]
        Q, j = u[1], u[3]
        if not Q or not j:
            continue
        vals = []
        for aa, bb in lines:
            u[10:19] = [
                (x + y * pow(t, k, P)) % P for x, y, k in zip(aa, bb, weights[10:19])
            ]
            s = u[11]
            if not s:
                break
            d = jac19(u[:20], which, u[20:])
            scale = (pow(Q, -4, P), Q * Q * j * pow(s, -1, P), j * pow(Q * s, -1, P))[
                which
            ]
            vals.append(d * scale % P)
        if len(vals) != 2:
            continue
        nodes.append(t)
        for c, v in zip(columns, vals):
            c.append(v)
        if len(nodes) == degree + 3:
            break
    assert len(nodes) == degree + 3
    f, g = [newton(nodes, column, degree) for column in columns]
    assert len(f) == len(g) == degree + 1 and gcd(f, g) == [1]
    print(NAMES[which], "full weight", degree, "leading", f[-1], g[-1], "gcd 1")


def check_flag_derivatives():
    """Check the closed first derivatives at high parameters not set to zero."""
    rng = Random(389)
    for which in range(3):
        for _ in range(35):
            src = [0] + [rng.randrange(1, P) for _ in range(19)]
            high = [rng.randrange(1, P) for _ in range(7)]
            Q, z, j, U, V = src[1:6]
            x, y = high[:2]
            src[11] = 0
            base = lpchart(src, which, high)[1]
            src[11] = 1
            changed = lpchart(src, which, high)[1]
            D = {
                k: (b.grad[0] - a.grad[0]) % P
                for k, a, b in zip(OUT, base, changed, strict=True)
            }
            if which == 0:
                assert D[8] == 0 and D[6] == 2 * Q**2 % P and D[5] == 4 * Q * j % P
                assert D[3] == Q * (5 * Q * y + 3 * U - 6 * z * j + j * x) % P
            elif which == 1:
                h = 224
                assert (10 * Q * D[8] - (6 - 3 * h) * j) % P == 0
                num = (
                    (20 - 74 * h) * Q**3
                    + (150 - 30 * h) * Q * U * j
                    + (50 - 215 * h) * Q * j**2 * z
                    - (20 + 109 * h) * Q * j**2 * x
                    + (-30 + 117 * h) * V * j**2
                    - (37 + 30 * h) * j**3 * y
                )
                assert (400 * Q**2 * j * D[6] - num) % P == 0
            else:
                assert D[8] == 0 and (3 * j * D[6] + Q * (44 + 3)) % P == 0
    print("Flag derivatives: 105 nonzero high-parameter samples")


def check():
    check_flag_derivatives()
    rng = Random(328764)
    for which in range(3):
        check_line(which)
        check_content(which, rng)
        check_critical(which)
    check_pure()


if __name__ == "__main__":
    saved = lib.P
    try:
        lib.P = P
        check()
    finally:
        lib.P = saved
