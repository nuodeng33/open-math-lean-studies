"""Rational checks for NORMAL.md. Run python -B normal.py, assertions enabled.

Only the displayed witness is specialized to S=X^16+z and R15=-4.
Jets carry the entire gradient, or the first two directional derivatives.
"""

from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Keep assertions enabled")

I = (3, *range(5, 15))
W = (*range(7), 8)
MOM = (0, 0, 0, 1, 0, -1, 0, 1, -1, 0, 1, 1, -1, 1, -1)
OFFSET = (Q(-1, 8), 1, 1, 0, 0, 0, 0, Q(1, 2))
NORMAL = tuple(
    -2 * sum(MOM[i + j] * a for i, a in zip(W, OFFSET)) for j in range(7)
) + tuple(MOM[i] for i in I)


class Jet:
    """Exact value, gradient, and second derivative along one fixed vector."""

    def __init__(self, x, grad=(), slope=0, second=0):
        self.x = Q(x)
        self.grad = grad or (Q(0),) * 18
        self.slope = Q(slope)
        self.second = Q(second)

    def __add__(self, b):
        if not isinstance(b, Jet):
            return Jet(self.x + b, self.grad, self.slope, self.second)
        return Jet(
            self.x + b.x,
            tuple(x + y for x, y in zip(self.grad, b.grad)),
            self.slope + b.slope,
            self.second + b.second,
        )

    __radd__ = __add__

    def __neg__(self):
        return self * -1

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return (-self) + b

    def __mul__(self, b):
        if not isinstance(b, Jet):
            return Jet(
                self.x * b,
                tuple(x * b for x in self.grad),
                self.slope * b,
                self.second * b,
            )
        return Jet(
            self.x * b.x,
            tuple(x * b.x + self.x * y for x, y in zip(self.grad, b.grad)),
            self.x * b.slope + self.slope * b.x,
            self.x * b.second + 2 * self.slope * b.slope + self.second * b.x,
        )

    __rmul__ = __mul__

    def reciprocal(self):
        c = 1 / self.x
        return Jet(
            c,
            tuple(-x * c**2 for x in self.grad),
            -self.slope * c**2,
            2 * self.slope**2 * c**3 - self.second * c**2,
        )

    def __truediv__(self, b):
        return self * (b.reciprocal() if isinstance(b, Jet) else Q(1, b))


def reduce_rows(rows):
    a = [list(map(Q, row)) for row in rows]
    pivots = []
    det = Q(1)
    for col in range(len(a[0])):
        i = len(pivots)
        if i == len(a):
            break
        k = next((j for j in range(i, len(a)) if a[j][col]), None)
        if k is None:
            continue
        if k != i:
            a[i], a[k] = a[k], a[i]
            det = -det
        pivot = a[i][col]
        det *= pivot
        a[i] = [x / pivot for x in a[i]]
        for j, row in enumerate(a):
            if j != i and row[col]:
                a[j] = [x - row[col] * y for x, y in zip(row, a[i])]
        pivots.append(col)
    return a, pivots, det


def solve(a, b):
    rows, pivots, det = reduce_rows([list(row) + [x] for row, x in zip(a, b)])
    assert pivots == list(range(len(a)))
    return tuple(row[-1] for row in rows), det


def square(f, i):
    return sum(x * f[i - j] for j, x in f.items() if i - j in f)


def flags(t, expected=None):
    """Input N/q. Recover both flags using the S=X^16+z prefix."""
    d, f, j, u, v, b = (t[i] for i in (10, 9, 8, 6, 5, 3))
    p = u - f * f + d * d * d - 2 * d * j
    w = v - d * d * f - 2 * f * j
    h = b - f * f * f + 2 * d * d * d * f - 6 * d * f * j
    k = h - 3 * f * p - 3 * d * w
    if expected is not None:
        assert (p, w, k) == expected
    D = {
        8: 1,
        6: 2 * d + k / (2 * w),
        5: 2 * f + k / (2 * p),
        3: 6 * d * f + k * h / (2 * p * w),
    }
    T = {i: t[i] - j * D.get(i, 0) for i in (12, 10, 9, 7, 6, 5, 3)}
    return D, T


def chart(src):
    q, d, f, j, u, v, g, n1, n2, r, s, *z = src
    K = q * q
    N = {
        12: q,
        10: q * d,
        9: q * f,
        8: j,
        7: 2 * q * d * f,
        6: u,
        5: v,
        4: g,
        2: n2,
        1: n1,
    }
    N[3] = (4 - square(N, 15)) / (2 * q)
    D, T = flags({i: x / q for i, x in N.items()})
    S = dict(enumerate(z))
    S[16] = 1
    M = S.copy()
    for i in range(9):
        M[i] = M.get(i, 0) + square(N, i + 16) * Q(1, 2)
    M[0] -= K * K / 8

    def output(i):
        return (
            square(M, i)
            - square(N, i)
            - square(S, i)
            + r * T.get(i, 0)
            + s * D.get(i, 0)
        )

    return z + [output(i) for i in I]


def value(src, direction=(0,) * 18):
    return chart(
        [
            Jet(x, tuple(Q(i == j) for j in range(18)), d)
            for i, (x, d) in enumerate(zip(src, direction))
        ]
    )


def grad(src):
    return sum(x * a for x, a in zip(value(src), NORMAL)).grad


def check_dual():
    assert NORMAL[:7] == (1, -2, -3, Q(5, 4), 3, Q(-13, 4), 1)
    v, det = solve(
        [[MOM[i + j] for i in range(7)] for j in range(7)],
        [-MOM[8 + j] for j in range(7)],
    )
    v += (Q(1),)
    assert det == 1 and v == (2, -1, 3, 3, 2, 2, -1, 1)
    # Coefficients of 2*h8*h3 - 3*h6*h5 on OFFSET + t*v.
    assert 2 * OFFSET[-1] * v[3] == 3 and 2 * v[-1] * v[3] - 3 * v[6] * v[5] == 12
    for shift in (Q(0), Q(-1, 4)):
        h = dict(zip(W, (x + shift * y for x, y in zip(OFFSET, v))))
        K = 2 * h[8]
        assert K > 0 and 2 * h[8] * h[3] == 3 * h[6] * h[5]
        t = {12: Q(1), 11: Q(0)}
        for i in range(10, 3, -1):
            target = (2 * h.get(i - 4, 0) + (K**2 / 4 if i == 4 else 0)) / K
            t[i] = (target - square(t, i + 12)) / 2
        t[3] = (4 / K - square(t, 15)) / 2
        assert t[7] == 2 * t[10] * t[9]
        D, T = flags(t, (Q(13, 16), Q(-1, 8), Q(5, 2)) if shift else (1, 1, 2))
        assert D == (
            {8: 1, 6: -9, 5: Q(-6, 13), 3: Q(-19, 13)}
            if shift
            else {8: 1, 6: 1, 5: 1, 3: 2}
        )
        assert [sum(x * MOM[i] for i, x in P.items()) for P in (D, T)] == (
            [-2, -2] if shift else [0, 0]
        )
    print(
        "Hankel determinant 1, two transverse candidates, one admissible pair of flags"
    )


def check_plane():
    base = [1, 0, 0, 0, 1, 1, 0, 3, -2, 0, 0] + [0] * 7
    g0 = grad(base)
    cols = []
    for i in range(11, 18):
        x = base.copy()
        x[i] = 1
        cols.append([a - b for a, b in zip(grad(x)[:7], g0[:7])])

    def point(r, s):
        x = base.copy()
        x[9:11] = r, s
        z, _ = solve(list(zip(*cols)), [-a for a in grad(x)[:7]])
        x[11:] = z
        assert not any(grad(x))
        return x, tuple(a.x for a in value(x))

    src, p = point(0, 0)
    assert src[11:] == [
        Q(-121, 24),
        Q(14, 3),
        Q(-59, 6),
        Q(-2, 3),
        Q(-37, 6),
        Q(-7, 6),
        Q(2, 3),
    ]
    _, pr = point(1, 0)
    _, ps = point(0, 1)
    a, b = pr[-1] - p[-1], ps[-1] - p[-1]
    c, d = pr[-2] - p[-2], ps[-2] - p[-2]
    assert (a, b, c, d) == (Q(1, 6), Q(5, 3), Q(1, 3), Q(1, 3))
    assert a * d - b * c == Q(-1, 2)
    print("Stationarity, affine plane, projection to R14,R13 with determinant -1/2")
    return src


def check_fold(src):
    mat, pivots, _ = reduce_rows([a.grad for a in value(src)])
    assert len(pivots) == 17 and 10 not in pivots
    v = [Q(i == 10) for i in range(18)]
    for i, p in enumerate(pivots):
        v[p] = -mat[i][10]
    curve = value(src, v)
    assert not any(a.slope for a in curve)
    second = sum(a.second * b for a, b in zip(curve, NORMAL))
    assert second == Q(-3850081588770732880027, 2006157802889799518472)
    print("Rank 17, ordinary fold, normal second derivative", second)


if __name__ == "__main__":
    check_dual()
    check_fold(check_plane())
