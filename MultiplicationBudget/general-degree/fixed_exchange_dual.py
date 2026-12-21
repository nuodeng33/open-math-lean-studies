"""Recompute the derivatives at the rational seed using two nilpotent variables.

Store the coefficients of 1, e, f, ef with e^2 = f^2 = 0. This
checks both ordinary columns and mixed derivatives, including i=j.
Only the seed and the intervals to compare come from fixed_exchange.
"""

from fractions import Fraction

from flint import arb, ctx, fmpq
from flint import fmpq_poly as P

import fixed_exchange as verified


class Jet:
    def __init__(self, a=0, b=0, c=0, d=0):
        self.data = tuple(i if isinstance(i, P) else P([i]) for i in (a, b, c, d))

    def __add__(self, x):
        if not isinstance(x, Jet):
            x = Jet(x)
        return Jet(*(a + b for a, b in zip(self.data, x.data)))

    __radd__ = __add__

    def __mul__(self, x):
        if not isinstance(x, Jet):
            x = Jet(x)
        a, b, c, d = self.data
        A, B, C, D = x.data
        return Jet(a * A, b * A + a * B, c * A + a * C, d * A + b * C + c * B + a * D)

    __rmul__ = __mul__


def direct(z, idx, jdx):
    x = lambda k: Jet(P([0] * k + [1]))
    y = [Jet(t, int(i == idx), int(i == jdx)) for i, t in enumerate(z)]
    L = x(4) + y[0] * x(2) + y[1] * x(1)
    H = x(8) + sum(y[i] * x(k) for i, k in enumerate((6, 5, 4, 3, 2, 1), 2))
    T = H * L
    V = (T, H, x(4), x(2), x(1), x(0))
    B = (H * H, H * x(2), H * x(1), L * x(2), L * x(1), x(3))
    block = lambda i, w: sum(y[j] * v for j, v in enumerate(w, i))
    M = T + block(8, V[1:-1])
    R = H + block(12, V[2:-1])
    G = M * R + block(28, V) + block(15, B) * fmpq(-1, 4)
    F = M * M + block(22, V) + G * y[21]
    result = F * G + block(34, V)
    ext = (B[1], B[4], B[5], B[3] + B[5] + B[1] * (-1), B[2] + B[5] * 2 + B[1] * (-1))
    return result, [G * e for e in ext]


def check():
    ctx.prec = 480
    z = [fmpq(str(Fraction(a))) for a in verified.SEED]
    u = [arb(t) for t in verified.SEED]
    total = 0
    for j in [-1, *verified.FREE]:
        full = verified.data(u) if j == -1 else verified.diff(verified.data, u, j)
        cols = []
        for i in range(40):
            Y, E = direct(z, i, j)
            cols.append(Y.data[1 if j == -1 else 3])
        cols.extend(v.data[0 if j == -1 else 2] for v in E)
        for i, c in enumerate(cols):
            for k in range(43):
                assert full[k, i].lower().fmpq() <= c[k] <= full[k, i].upper().fmpq(), (
                    j,
                    i,
                    k,
                    full[k, i],
                    c[k],
                )
                total += 1
    print("independent rational dual numbers vs ball differences, coefficients", total)


if __name__ == "__main__":
    check()
