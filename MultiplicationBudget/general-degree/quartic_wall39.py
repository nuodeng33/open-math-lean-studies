"""Low lines on all three history-39 walls, modulo 65537.

Requires fold_plane39.py, label_walls39.py, critical_39.py and their imports.
All directions of degree <=8 with no row 7 are tested, without the head conic.
"""

from contextlib import redirect_stdout
from io import StringIO

import numpy as np
from flint import nmod_mat as Mat

import fold_plane39 as fp
from critical_39 import a as seed
from critical_39 import prime as p
from critical_39 import slots

if not __debug__:
    raise RuntimeError("enable assertions")
# This module also checks the original two walls when imported.
with redirect_stdout(StringIO()):
    import label_walls39 as lw

assert p == fp.p == 65537 and slots == [3, *range(5, 55)]
X = lw.X
col = lw.col
coeff = lw.coefficient


def mat(rows):
    return Mat([[int(x) % p for x in row] for row in rows], p)


def octics(k):
    # Restrict row 3 by the tangent equation. Dehomogenize at m=1
    # merely to interpolate forms, homogenized in the rank calculation.
    out = []
    for i, j in fp.grid(2, 5):
        z = np.zeros(55, dtype=np.int64)
        z[[8, 6, 5]] = [1, i, j]
        z[3] = -int(k @ z) % p
        out.append(z)
    return np.array(out)


def line_rank(name, values, expected):
    ij = list(fp.grid(2, 5))
    basis = mat([[pow(i, a, p) * pow(j, b, p) % p for a, b in ij] for i, j in ij])
    forms = (basis.inv() * mat(values)).transpose().tolist()
    pos = {z: i for i, z in enumerate(fp.grid(2, 6))}
    rows = []
    assert len(forms) == 4
    for degree, form in enumerate(forms, 2):
        assert all(i + j <= degree or not w for (i, j), w in zip(ij, form))
        for u, v in fp.grid(2, 6 - degree):
            row = [0] * len(pos)
            for (i, j), w in zip(ij, form):
                if w:
                    row[pos[i + u, j + v]] = w
            rows.append(row)
    assert (len(rows), len(pos)) == (34, 28)
    rank = mat(rows).rank()
    print(name, "octics 34 x 28 rank", rank)
    assert rank == expected


def fold():
    with redirect_stdout(StringIO()):
        setup = fp.start()
    line_rank("fold", fp.jet(octics(setup[1]), setup), 28)


def label(kind):
    print("wall", "DX" if kind else "D0")
    z = seed.copy()
    z[23] = 0
    Z, den, V, D, _F, _G, A, B = lw.chart(z, kind)
    H = V[1]
    J = []
    for i in range(51):
        vals = []
        for n in range(16):
            q = z.copy()
            q[i] += n
            vals.append(lw.scaled(q, kind))
        t = sum(int(lw.inv[1, j]) * y for j, y in enumerate(vals))
        J.append(coeff((t - (2 * Z if kind and i == 22 else 0)) * pow(den, -1, p)))
    R = mat(J).transpose().inv()
    k = np.zeros(55, dtype=np.int64)
    k[slots] = [int(x / R[23, 0]) for x in R.tolist()[23]]
    M = mat([R.tolist()[j] for j in [23, 2, 3]])
    C = mat([R.tolist()[j] for j in [23, 2, 3, 4, 6, 7]])
    vint = lw.vand(68)

    def inverse(P):
        return [int(y) for y in (R * col(coeff(P))).entries()]

    def jets(P):
        q = [z, inverse(P)]
        assert not q[1][23]
        out = []
        for j in range(2, 6):
            samples = []
            for n in range(68):
                pt = [
                    sum(v * pow(n, i, p) for i, v in enumerate(seq)) % p
                    for seq in zip(*q)
                ]
                samples.append(
                    lw.scaled(pt, kind) - (2 * pt[22] if kind else 1) * (Z + n * P)
                )
            err = sum(int(vint[j, n]) * y for n, y in enumerate(samples))
            q.append([(-x * pow(den, -1, p)) % p for x in inverse(err)])
            out.append(q[-1][23])
        return out

    line_rank(
        "label",
        [jets(sum(int(t) * X**i for i, t in enumerate(v) if t)) for v in octics(k)],
        27,
    )
    low = [6, 5, 3]
    U = mat([[row[slots.index(i)] for i in low] for row in M.tolist()])
    assert U.det()
    solve = U.inv() * M

    def calibrated(Q):
        v = (solve * col(coeff(Q))).entries()
        return Q - sum(int(b) * X**i for b, i in zip(v, low))

    basis = [calibrated(H * X**i) for i in [4, 2, 1]]
    lines = mat([(C * col(coeff(t))).entries() for t in basis])
    assert lines.rank() == 1
    T = basis[0] + z[0] * basis[1] + z[1] * basis[2]
    J0 = int(lines[2, 3]) * basis[1] - int(lines[1, 3]) * basis[2]
    assert J0[10] and T[12] == 1
    assert not (C * col(coeff(T))).rank() and not (C * col(coeff(J0))).rank()
    assert mat([coeff(v) for v in [*[D * r for r in V], A, B, H]]).rank() == 9

    def second(v):
        vals = []
        for n in range(16):
            zz = [(a + n * b) % p for a, b in zip(z, v)]
            vals.append(lw.scaled(zz, kind))
        return sum(int(lw.inv[2, n]) * v for n, v in enumerate(vals))

    def mixed(P, v, Hvv, Q):
        w = inverse(Q)
        q = second([x + y for x, y in zip(v, w)]) - Hvv - second(w)
        if kind:
            q -= 2 * (v[22] * Q + w[22] * P)
        return coeff(q * pow(den, -1, p))

    jets2 = []
    for i, Pi in enumerate(basis):
        v = inverse(Pi)
        for Pj in basis[: i + 1]:
            jets2.append((M * col(mixed(Pi, v, second(v), Pj))).entries())
    print("calibration det and ranks", U.det(), lines.rank(), mat(jets2).rank())
    assert mat(jets2).rank() == 3

    def derivative(P):
        v = inverse(P)
        q = second(v)
        return C * mat([mixed(P, v, q, X**j) for j in slots]).transpose()

    R0, R1 = derivative(T), derivative(J0)

    def rows(a, b):
        return mat(M.tolist() + (R0 * a + R1 * b).tolist())

    def product_matrix(a, b):
        W = rows(a, b)
        allrows = []
        for q in [1 + 0 * X, X, X**2, X**4, H, T * a + J0 * b]:
            Q = mat([coeff(X**i * q) for i in range(1, 29)]).transpose()
            allrows.extend((W * Q).tolist())
        return mat(allrows)

    J00, J11 = product_matrix(1, 0), product_matrix(1, 1)
    J22 = (product_matrix(1, 2) - J11 - J11 + J00) * pow(2, -1, p)
    assert J00.rank() == 27 and product_matrix(0, 1).rank() == 28
    assert not (J00 * col([int(D[i]) for i in range(1, 29)])).rank()
    ws = [0, 0, 0, 1, 1, 1, 1, 1, 1] * 5 + [1, 1, 1, 2, 2, 2, 2, 2, 2]
    samples = [
        (J00 + (J11 - J00 - J22) * t + J22 * (t * t % p)).tolist() for t in range(28)
    ]
    vinv = lw.vand(28)
    minors = []
    for ix in [
        [
            44,
            51,
            31,
            33,
            35,
            18,
            2,
            21,
            15,
            22,
            41,
            0,
            26,
            13,
            43,
            42,
            39,
            1,
            9,
            19,
            46,
            32,
            25,
            38,
            8,
            47,
            5,
            24,
        ],
        [
            31,
            25,
            11,
            16,
            52,
            17,
            10,
            8,
            2,
            51,
            48,
            42,
            41,
            6,
            40,
            28,
            38,
            47,
            53,
            26,
            49,
            24,
            7,
            22,
            43,
            35,
            12,
            27,
        ],
    ]:
        vals = [int(mat([block[j] for j in ix]).det()) for block in samples]
        poly = lw.pol((vinv * col(vals)).entries())
        assert poly.degree() == sum(ws[j] for j in ix)
        minors.append(poly)
    assert minors[0].gcd(minors[1]) == X**3
    print(
        "mixed pencil degrees",
        [m.degree() for m in minors],
        "gcd",
        minors[0].gcd(minors[1]),
    )
    Q0 = [q * r for i, q in enumerate(V) for r in V[i:]]
    high = mat([[int(q[i]) for q in Q0] for i in range(15, 25)])
    null, dim = high.nullspace()
    Q = [sum(q * int(null[i, j]) for i, q in enumerate(Q0)) for j in range(dim)]
    assert not any(q.degree() > 14 for q in Q)
    assert mat([[int(q[i]) for q in Q] for i in range(15)]).rank() == 14
    end = mat(
        [
            row
            for q in [X**0, D]
            for row in (
                rows(1, 0) * mat([coeff(q * r) for r in Q]).transpose()
            ).tolist()
        ]
    )
    print("ranks at true direction", J00.rank(), end.rank())
    assert end.rank() == 8


if __name__ == "__main__":
    fold()
    for kind in [0, 1]:
        label(kind)
    print("PASS")
