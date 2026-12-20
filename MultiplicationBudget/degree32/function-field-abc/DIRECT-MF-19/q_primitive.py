"""Q-PRIMITIVE.md: exact transverse identities and equal-base weighted curves.

Python 3.10+, no dependencies. Run python -IB q_primitive.py.
"""

from itertools import pairwise
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


class Laurent:
    """Integer coefficients, Laurent in t and polynomial in the named symbols."""

    def __init__(self, value):
        if isinstance(value, str):
            self.c = {(0, (value,)): 1}
        elif isinstance(value, dict):
            self.c = {m: x for m, x in value.items() if x}
        else:
            self.c = {(0, ()): value} if value else {}

    def __add__(a, b):
        out = a.c.copy()
        for m, x in coerce(b).c.items():
            out[m] = out.get(m, 0) + x
        return Laurent(out)

    __radd__ = __add__

    def __neg__(a):
        return Laurent({m: -x for m, x in a.c.items()})

    def __sub__(a, b):
        return a + (-b)

    def __rsub__(a, b):
        return -a + b

    def __mul__(a, b):
        out = {}
        for (i, s), x in a.c.items():
            for (j, h), y in coerce(b).c.items():
                m = (i + j, tuple(sorted(s + h)))
                out[m] = out.get(m, 0) + x * y
        return Laurent(out)

    __rmul__ = __mul__

    def coeff(self, degree):
        return Laurent({(0, s): v for (k, s), v in self.c.items() if k == degree})

    def __eq__(a, b):
        return a.c == coerce(b).c


def coerce(v):
    return v if isinstance(v, Laurent) else Laurent(v)


def tp(i):
    return Laurent({(i, ()): 1})


def check_jets(which):
    # Normalize Q=1. On Q1 use delta=2z and eliminate V instead of
    # introducing any denominators. This is an invertible change over Q.
    x, y, c, m12, m10, m9, m7, j, U, V, n3, z, e, b = map(
        Laurent,
        ["x", "y", "c", "m12", "m10", "m9", "m7", "j", "U", "V", "n3", "z", "e", "b"],
    )
    t, a = tp(1), tp(-1)
    if which:
        V = x * y - c + j * y - 2 * z
        b = t * z + tp(2) * e
    d, f = x - a, y - b
    G = c - a * f - b * d
    B6, B5 = d - a, f - b
    B3 = G - a * B5 - b * B6
    h12 = m12 - a * d
    H6 = m10 - b * f - d * h12
    H5 = m9 - a * G - f * h12
    H3 = m7 - G * h12 - a * H5 - b * H6
    u, v, L = U - t * H6 - j * B6, V - t * H5 - j * B5, n3 - t * H3 - j * B3
    k = L - (y - 3 * b) * u - (x - 3 * a) * v
    raw = [
        2 * u * v,
        2 * u * v * B6 + k * u,
        2 * u * v * B5 + k * v,
        2 * u * v * B3 + k * L,
    ]
    D = [tp(2 if which else 4) * f0 for f0 in raw]
    assert all(i >= 0 for d0 in D for i, _ in d0.c)
    D8, D6, D5, D3 = D
    if not which:
        assert [d0.coeff(0) for d0 in D] == [0, 2 * b, 0, 2 * b * (y - 4 * b)]
        assert D8.coeff(1) == -2 * b
        assert D5.coeff(1) == 2 * b * (3 * b - y)
        assert (D3 - (y - 4 * b) * D6).coeff(1) == 2 * b * (
            -3 * b * x - 2 * c + 2 * x * y - V - 4 * b * j + j * y
        )
    else:
        assert D8.coeff(0) == 2 * z
        assert D6.coeff(0) == (
            -n3
            + c * x
            + 2 * e
            + 2 * m12 * y
            - 2 * m9
            - x * x * y
            + U * y
            - V * j
            + j * j * y
        )
        assert (D5 - y * D8).coeff(0) == (D5 - y * D8).coeff(1) == 0
        diff = D3 - y * D6 - (j * y - V) * D8
        assert diff.coeff(0) == 0
        assert diff.coeff(1) == 2 * z * (-n3 + U * y + (x + j) * (j * y - V))
    print(
        f"Q{which}: Laurent cancellation and normalized first derivatives verified over Z"
    )


P = 1009
OUT = [3, *range(5, 23), 24]
I = (*range(7), 8)


def xp(i, k=1):
    return {i: k}


def plus(a, b, r=1):
    out = a.copy()
    for i, v in b.items():
        out[i] = (out.get(i, 0) + r * v) % P
    return out


def mul(a, b):
    out = {}
    for i, u in a.items():
        for j, v in b.items():
            out[i + j] = (out.get(i + j, 0) + u * v) % P
    return out


def det(rows):
    a = [r.copy() for r in rows]
    result = 1
    for j in range(len(a)):
        i = next((i for i in range(j, len(a)) if a[i][j] % P), None)
        if i is None:
            return 0
        if i != j:
            a[j], a[i] = a[i], a[j]
            result = -result
        inv = pow(a[j][j], -1, P)
        result = result * a[j][j] % P
        for i in range(j + 1, len(a)):
            if a[i][j]:
                q = a[i][j] * inv % P
                for k in range(j + 1, len(a)):
                    a[i][k] = (a[i][k] - q * a[j][k]) % P
    return result


def jac(which, vals):
    # The radial column is reduced to N^2, the eight mean columns to M X^i.
    # On Q1 the A column has already been divided by s.
    x, y, m12, c, m10, m9, m8, m7, z, j, U, V, g, n3, n2, n1, r, s, *low = vals
    M = {
        16: 1,
        14: x,
        13: y,
        12: m12,
        11: c,
        10: m10,
        9: m9,
        8: m8,
        7: m7,
        **dict(enumerate(low)),
    }
    b = 0 if which else z
    N = {10: -1, 8: j, 7: 2 * b - y, 6: U, 5: V, 4: g, 3: n3, 2: n2, 1: n1}
    C = plus(xp(0, r), N, -2)
    if which:
        D = {8: 1, 6: z, 5: y, 3: y * z + j * y - V}
        Dt = {3: -n3 + U * y + (x + j) * (j * y - V)}
        Nt = {12: 1, 10: x, 9: y, 7: x * y + j * y - V}
        Z = {6: 1, 3: y}
    else:
        D = {6: 1, 3: y - 4 * b}
        Dt = {
            8: -1,
            5: 3 * b - y,
            3: -3 * b * x - 2 * c + 2 * x * y - V - 4 * b * j + j * y,
        }
        Nt = {12: 1, 10: x, 9: y - b, 7: c - x * b}
        Z = plus(mul(C, xp(7, 2)), xp(3, -4 * s))
    columns = [mul(M, xp(i)) for i in I] + [mul(N, N), plus(mul(C, Nt), Dt, s), Z]
    for i in (8, 6, 5, 4, 3, 2, 1):
        col = mul(C, xp(i))
        if which and i in (8, 5):
            col = plus(col, xp(3, s * (y if i == 8 else -1)))
        columns.append(col)
    columns.extend([N, D])
    assert len(columns) == 20
    return det([[u.get(i, 0) % P for i in OUT] for u in columns])


def weights(which):
    return [
        *range(2, 10),
        3 - which,
        2,
        4,
        5,
        6,
        7,
        8,
        9,
        10,
        14 - 2 * which,
        *range(16, 9, -1),
    ]


def polyadd(a, b, r=1):
    v = [0] * max(len(a), len(b))
    for j, t in enumerate(a):
        v[j] = t
    for j, t in enumerate(b):
        v[j] = (v[j] + r * t) % P
    return trim(v)


def trim(x):
    while x and not x[-1]:
        x.pop()
    return x


def polyprod(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, v in enumerate(a):
        for j, t in enumerate(b):
            c[i + j] = (c[i + j] + v * t) % P
    return trim(c)


def interpolate(vals):
    r = []
    fac = [1]
    for j in range(len(vals)):
        r = polyadd(r, fac, vals[0])
        vals = [(b - a) % P for a, b in pairwise(vals)]
        fac = polyprod(fac, [-j * pow(j + 1, -1, P), pow(j + 1, -1, P)])
    return trim(r)


def gcd(a, b):
    a = a.copy()
    b = b.copy()
    while b:
        while len(a) >= len(b):
            q = a[-1] * pow(b[-1], -1, P) % P
            for j, c in enumerate(reversed(b), 1):
                a[-j] = (a[-j] - q * c) % P
            trim(a)
        a, b = b, a
    return [v * pow(a[-1], -1, P) % P for v in a]


def line(which, start, speed):
    # Weighted degree from the output rows and the column weights.
    wt = weights(which)
    col_weights = (
        [16 - i for i in I]
        + [12, 10, 12 + wt[8] + (wt[17] if which else 0)]
        + [12 + wt[j] for j in (9, 10, 11, 12, 13, 14, 15, 16, 17)]
    )
    deg = sum(32 - i for i in OUT) - sum(col_weights)
    assert deg == (61, 52)[which]
    return interpolate(
        [
            jac(
                which,
                [
                    (a + b * pow(t, w, P)) % P
                    for a, b, w in zip(start, speed, wt, strict=True)
                ],
            )
            for t in range(deg + 4)
        ]
    )


def pencil(rows):
    # Reduced row echelon form, free indices in ascending order.
    a = [r.copy() for r in rows]
    piv = []
    for i in range(20):
        j = len(piv)
        r = next((l for l in range(j, len(a)) if a[l][i] % P), None)
        if r is None:
            continue
        a[j], a[r] = a[r], a[j]
        inv = pow(a[j][i], -1, P)
        a[j] = [x * inv % P for x in a[j]]
        for h in range(len(a)):
            if j != h:
                a[h] = [(u - a[h][i] * v) % P for u, v in zip(a[h], a[j])]
        piv.append(i)
    assert len(piv) == 18
    ret = []
    for i in range(20):
        if i not in piv:
            sol = [0] * 20
            sol[i] = 1
            for j, col in enumerate(piv):
                sol[col] = -a[j][i] % P
            assert all(sum(u * v for u, v in zip(r, sol)) % P == 0 for r in rows)
            ret.append(sol)
    return ret


def corner(which, vals):
    # 0: the pure X^6+yX^3 flag; 1: delta=0, with normalized sixth coefficient z.
    x, y, m12, c, m10, m9, m8, m7, z, j, U, V, g, n3, n2, n1, r, s, *low = vals
    M = {
        16: 1,
        14: x,
        13: y,
        12: m12,
        11: c,
        10: m10,
        9: m9,
        8: m8,
        7: m7,
        **dict(enumerate(low)),
    }
    if which:
        V = j * y + x * y - c
    N = {10: -1, 8: j, 7: -y, 6: U, 5: V, 4: g, 3: n3, 2: n2, 1: n1}
    C = plus(xp(0, r), N, -2)
    D = {8: 1, 6: z, 5: y, 3: y * z + c - x * y} if which else {6: 1, 3: y}
    cols = [mul(M, xp(i)) for i in I] + [mul(N, N), N, D]
    if which:
        cols += [mul(C, {8: 1, 5: y}), {6: s, 3: s * y}]
    else:
        cols += [mul(C, xp(8)), mul(C, xp(5))]
    cols.extend(mul(C, xp(i)) for i in (6, 4, 3, 2, 1))
    assert (2 * V + c) % P == (789, 805)[which] and s
    a, b = pencil([[u.get(i, 0) % P for i in OUT] for u in cols])

    def val(t):
        # Cramer columns replacing column j by the first coordinate vector.
        m = dict(zip(OUT, [(u + t * v) % P for u, v in zip(a, b)]))
        A = [[m.get(i + j, 0) for j in I] for i in I]
        v = {}
        for jj, j in enumerate(I):
            if j in (8, 6, 5, 3):
                v[j] = det(
                    [
                        row[:jj] + [int(ii == 0)] + row[jj + 1 :]
                        for ii, row in enumerate(A)
                    ]
                )
        C0 = (
            v[8] * (2 * v[3] + y * v[6] + x * v[5] - (2 * c - x * y) * v[8])
            - 3 * v[6] * v[5]
        )
        return det(A), C0 % P

    f, h = map(interpolate, zip(*(val(i) for i in range(17))))
    assert len(f) == 9 and len(h) == 15 and gcd(f, h) == [1]
    assert (f[-1], h[-1]) == ((372, 183), (663, 250))[which]
    print(f"corner {which}: rank 18, degrees 8, 14; leading {f[-1]}, {h[-1]}; gcd 1")


def point(seed):
    return [
        ((i + 1) ** 3 + seed * (i + 7) ** 2 + 7 * seed**2 + 97 * i + 43) % P
        for i in range(25)
    ]


def check_curves(which):
    # The first 15 start values and velocities (the base) are the same.
    a, b = point(7), point(31)
    a2, b2 = a[:15] + point(17)[15:], b[:15] + point(43)[15:]
    first = line(which, a, b)
    second = line(which, a2, b2)
    assert len(first) == len(second) == (62, 53)[which]
    assert (first[-1], second[-1]) == ((675, 84), (90, 256))[which]
    assert gcd(first, second) == [1]
    print(
        f"Q{which}: degrees {len(first) - 1}, {len(second) - 1}; leading {first[-1]}, {second[-1]}; gcd 1"
    )


if __name__ == "__main__":
    assert all(P % i for i in range(2, isqrt(P) + 1))
    for which in (0, 1):
        check_jets(which)
        check_curves(which)
        corner(which, point(1))
