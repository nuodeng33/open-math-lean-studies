"""Simultaneous coefficient perturbations for the five-face certificate."""

from flint import arb


class Majorant:
    """Upper bounds at zero and for the change on the target box."""

    def __init__(self, base, change=0):
        self.base = base
        self.change = change

    def __neg__(self):
        return self

    def __add__(self, y):
        if not isinstance(y, Majorant):
            y = Majorant(abs(y))
        return Majorant(self.base + y.base, self.change + y.change)

    __radd__ = __add__
    __sub__ = __add__
    __rsub__ = __add__

    def __mul__(self, y):
        if not isinstance(y, Majorant):
            y = Majorant(abs(y))
        return Majorant(
            self.base * y.base, self.base * y.change + self.change * (y.base + y.change)
        )

    __rmul__ = __mul__


def system(z, par, mode, S, Z, half):
    """The four eliminations by monic division at arbitrary S, Z."""
    G, J, U, V, f, L, d, K = z
    A, C, e = par
    a, b = S[14] - d, S[13] - f
    g = S[11] - a * f - b * d
    T = {12: 1, 10: d, 9: f, 8: L, 7: g, 6: U, 5: V, 4: G, 3: J}

    def conv(x, y, i):
        return sum(t * y[i - j] for j, t in x.items() if i - j in y)

    B = {}
    for j in range(8, -1, -1):
        B[j] = conv(T, T, 16 + j) - conv(S, B, 16 + j)
    D = B.copy()
    D[0] = D[0] - K * half * half

    def low(i):
        return (
            conv(T, T, i)
            - conv(S, B, i)
            + K * half * half * (S.get(i, 0) - conv(D, D, i))
        )

    w = -low(15)
    Z = {**Z, 14: A, 13: C, 15: 1}

    def F(i):
        return low(i) + w * Z.get(i, 0)

    for i in (14, 13, 12):
        T[i - 12] = -F(i) * half
    D0, E0 = d - a, f - b
    C0 = g - a * E0 - b * D0
    mu = S[12] - a * d
    H6 = S[10] - b * f - d * mu
    H5 = S[9] - a * g - f * mu
    H3 = S[7] - g * mu - a * H5 - b * H6
    p, v, h = U - H6 - L * D0, V - H5 - L * E0, J - H3 - L * C0
    k = h - (2 * E0 - f) * p - (2 * D0 - d) * v
    o = F(8)
    j6, j5, j3 = F(6) - D0 * o, F(5) - E0 * o, F(3) - C0 * o
    return [
        F(11),
        F(10),
        F(9),
        F(7),
        2 * v * j6 - o * k,
        p * j5 - v * j6,
        p * j3 - h * j6 if mode == "s" else v * j3 - h * j5,
        w * K - e,
    ], [p if mode == "s" else v, w]


def changes(norms, params, mode, shift, bits):
    # With H as in TRIPLE.md, bound each additional slot of weight j
    # before the last rescaling by 2^(-bits*j) + 2^(-2*bits).
    ratio = arb(2) ** (-shift)
    unit = arb(2) ** (-bits)

    def bound(j):
        return Majorant(0, (unit**j + unit**2) * ratio**j)

    S = {i: bound(16 - i) for i in range(15)}
    S[16] = 1
    Z = {i: bound(15 - i) for i in (3, 5, 6, 7, 8, 9, 10, 11, 12)}
    rows, guards = system(
        [Majorant(a + arb("0.005")) for a in norms],
        [Majorant(a) for a in params],
        mode,
        S,
        Z,
        arb("0.5"),
    )
    return [f.change for f in rows], [g.change for g in guards]
