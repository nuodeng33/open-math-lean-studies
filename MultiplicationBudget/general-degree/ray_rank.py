"""Test dominance of bounded two-position boundary strata at seven products."""

from random import Random

import numpy as np
from flint import nmod_mat

P = 1009
K = 43


class Jet:
    def __init__(self, val, mat=None):
        self.v = np.array(val, dtype=np.int64).reshape(-1) % P
        self.j = np.zeros((K, 1), np.int64) if mat is None else mat % P

    def __add__(self, other):
        b = jet(other)
        return Jet(self.v + b.v, self.j + b.j)

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.v, -self.j)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return jet(b) + (-self)

    def __mul__(self, other):
        b = jet(other)
        return Jet(self.v * b.v, self.v * b.j + self.j * b.v)

    __rmul__ = __mul__

    def __truediv__(self, b):
        c = jet(b)
        assert c.v.size == 1
        z = pow(int(c.v[0]), -1, P)
        return self * Jet(z, (-z * z % P) * c.j)


def jet(x):
    return x if isinstance(x, Jet) else Jet(x)


def determinant(label, seed=15, order="D"):
    choices = Random(seed)
    zz = iter(
        Jet(choices.randrange(1, P), np.eye(K, 1, -i, dtype=np.int64)) for i in range(K)
    )
    take = lambda: next(zz)
    row = lambda n: [take() for _ in range(n)]
    distinct = label.startswith("s_")
    l, m, u, v = row(4)
    h = u * v / 2 if label in ("s_OF", "s_FF") else take()
    a4, a2, a1 = row(3)
    P0 = row(4)
    R = [1, *row(3)]
    f, g, w = row(6), row(6), row(6)
    pos = take()

    def sq(z):
        a, b, c, d = z
        return [
            a * a,
            2 * a * c,
            2 * a * d,
            2 * b * c - u * b * b,
            2 * b * d - v * b * b,
            2 * c * d - h * b * b,
        ]

    def corrected(typ, t):
        if typ == "O":
            q = sq(row(4))
            q[2] -= 4 * t
            return q
        if typ == "X":
            a, c, e = row(3)
            return [0, a, -4 * t, c, 0, e]
        if typ == "F":
            a, c, d, e = row(4)
            return [0, a, v * a / u - 4 * t, c, d, e]
        if typ == "Y":
            b, d, e = row(3)
            return [0, 0, b, 0, d, e]
        if typ == "Z":
            s, b, d, e = row(4)
            return [s * s, 0, b, 0, d, e]

    def lin(x, y, c=1):
        return [a + c * b for a, b in zip(x, y, strict=True)]

    if distinct:
        pos2 = take()
        t = 0 if "Z" in label else take()
        t1 = 0 if order == "L" else t
        t2 = 0 if order == "R" else (-t if order == "E" else t)
        A = corrected(label[2], t1)
        B = corrected(label[3], t2)
        s0 = lin(sq(lin(P0, R, pos)), A, -1)
        s1 = lin(sq(lin(P0, R, pos2)), B, -1)
        T1 = [(b - a) / (4 * (pos2 - pos)) for a, b in zip(s0, s1, strict=True)]
        T0 = lin([jet(x) / 4 for x in s0], T1, -pos)
    else:
        if label == "two":
            r, x, s = row(3)
            s2 = 2 * x / u - s
            e = v * x * (s + s2) - h * (s * s + s * s2 + s2 * s2)
            y = (e + h * s * s) / (2 * x)
            y2 = (e + h * s2 * s2) / (2 * x)
            q = sq([r, s, x, y])
            if order == "E":
                q[2] = r * (y + y2)
        elif label == "zero":
            r, s, y = row(3)
            q = sq([r, s, 0, 0 if order == "D" else y])
            if order == "D":
                q[2] = y
            if order == "E":
                q[2] = 0
        elif label == "null":
            c, d, e = row(3)
            q = [0, 0, 0, c, d, e]
        elif label == "tangent":
            b, c, d, e = row(4)
            q = [0, 0, b, c, d, e]
        elif label == "parallel":
            b, c, e = row(3)
            q = [0, 0, b, c, v * c / u, e]
        elif label == "escape":
            r, b, d, e = row(4)
            q = [r * r, 0, b, 0, d, e]
        elif label == "vanish":
            r, b, d = row(3)
            q = [r * r, 0, b, 0, d, 0]
        elif label == "cone":
            b, d, e = row(3)
            q = [0, 0, b, 0, d, e]
        if label == "tangent":
            der = [0, *row(5)]
        elif label == "escape":
            der = [*row(3), 0, *row(2)]
        else:
            der = row(6)
        s = lin(P0, R, pos)
        q0 = sq(s)
        q1 = lin(lin(sq(lin(s, R)), q0, -1), sq(R), -1)
        T1 = [jet(x) / 4 for x in lin(q1, der, -1)]
        T0 = lin([jet(x) / 4 for x in lin(q0, q, -1)], T1, -pos)
    assert next(zz, None) is None
    X = Jet(np.arange(43))
    S = X * X
    Q = S * S
    L = Q + l * S + m * X
    H = (
        Q * Q
        + (u + 2 * l) * Q * S
        + (v + 2 * m) * Q * X
        + a4 * Q
        + (h + u * m + v * l + 2 * l * m) * S * X
        + a2 * S
        + a1 * X
    )
    T = H * L
    V = [T, H, Q, S, X, 1]
    U = [H, L, S, X]
    low = [H * H, H * S, H * X, L * S, L * X, S * X]

    def lc(z, cols):
        return sum((a * b for a, b in zip(z, cols, strict=True)), Jet(0))

    F = T * T + T * lc(P0, U) + lc(T0, low) + lc(f, V)
    G = T * lc(R, U) + lc(T1, low) + lc(g, V)
    Y = F * G + lc(w, V)
    A = nmod_mat(Y.j.tolist(), P)
    return int(A.det()), A.rank()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for typ in (
        "s_OX",
        "s_OF",
        "s_OY",
        "s_FF",
        "s_ZZ",
        "s_OZ",
        "two",
        "zero",
        "null",
        "tangent",
        "parallel",
        "escape",
        "vanish",
        "cone",
    ):
        cases = {
            "s_OX": "DELR",
            "s_OF": "DELR",
            "s_OY": "DER",
            "s_FF": "DELR",
            "s_ZZ": "D",
            "s_OZ": "L",
            "two": "EL",
            "zero": "DEL",
            "null": "E",
            "tangent": "D",
            "parallel": "D",
            "escape": "E",
            "vanish": "E",
            "cone": "E",
        }[typ]
        tested = [(case, determinant(typ, order=case)) for case in cases]
        assert all(a and r == 43 for case, (a, r) in tested)
        print(typ, tested)
    print("PASS")
