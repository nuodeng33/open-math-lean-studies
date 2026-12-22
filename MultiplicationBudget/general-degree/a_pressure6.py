"""Exact checks of the six-product A chart and the planes in SURFACE-32.md.

Run python -B a_pressure6.py with python-flint. No special repository dependencies.
"""

from random import Random

from flint import fmpq as Q
from flint import fmpq_mat as mat
from flint import fmpq_poly as poly

if not __debug__:
    raise RuntimeError("enable assertions")
X = poly([0, 1])
HROWS = (14, 13, 12, 11, 10, 9, 7)
UROWS = (8, 6, 5, 4, 3, 2, 1)
RROWS = (16, 14, 13, 12, 8, 11, 10, 9, 7, 6, 5, 3)
LOW = (4, 2, 1)


def part(v, rows):
    return sum((X**i * x for i, x in zip(rows, v, strict=True)), poly([]))


def chart(data, H=None, check=False):
    if H is None:
        H = [Q(0)] * 7
    # j here is the coefficient of D in T + j D, written as theta in the note.
    a, b, A, B, w, j, z0, n4, n2, n1, tau, r, s, *u = data
    x, y, h12, z, h10, h9, h7 = H
    S0 = X**16 + part(H, HROWS)
    S = S0 + part(u, UROWS)
    d = x - a
    f = y - b
    G = z - d * b - f * a
    chi = G - A * f - B * d + 2 * A * B
    c = h12 - w - d * a
    t6 = h10 - w * (A + a) - f * b - c * d
    t5 = h9 - w * (B + b) - a * G - c * f
    t3 = h7 - w * chi - b * (t6 + w * A) - a * (t5 + w * B) - c * G
    D = X**8 + A * X**6 + B * X**5 + chi * X**3
    T = X**12 + d * X**10 + f * X**9 + G * X**7 + t6 * X**6 + t5 * X**5 + t3 * X**3
    P = T + j * D
    L = part([n4, n2, n1], LOW)
    U, V = divmod(P * P, S0)
    k = -1 / V[15]
    h = k * (U - U[0]) / 2 + z0
    R = 2 * S * h + tau * h * h - k * (P + L) ** 2 + r * T + s * D
    assert R[15] == 1 and R.degree() <= 16 and h[7] == 0
    if check:
        assert k * tau > 0
        M = S + tau * h
        # Recompute the original mean with its free eight slots.
        F = (T + w * D) * (X**4 + a * X**2 + b * X) + c * T
        assert (M - F).degree() <= 8 and (M - F)[7] == 0
        Y = M * M - (tau * k) * (P + L) ** 2 + tau * (r * T + s * D)
        assert Y == S**2 + tau * R
        Z = X**16
        for i in reversed(range(16)):
            Z += X**i * (Y - Z**2)[i + 16] / 2
        assert Z - Z[0] == S and (Y - Z**2)[15] == tau
    return [*u, tau, *[R[i] for i in RROWS]], (k, h, T, D, P + L, S)


# Use exact second-order power series over Q for all scalar parameters.
def series(data, step, H):
    class J:
        def __init__(self, a=0, b=0, c=0):
            self.a, self.b, self.c = a, b, c

        def lift(self, y):
            return y if isinstance(y, J) else J(y)

        def __add__(self, y):
            y = self.lift(y)
            return J(self.a + y.a, self.b + y.b, self.c + y.c)

        __radd__ = __add__

        def __neg__(self):
            return J(-self.a, -self.b, -self.c)

        def __sub__(self, y):
            return self + (-y)

        def __rsub__(self, y):
            return -self + y

        def __mul__(self, y):
            y = self.lift(y)
            return J(
                self.a * y.a,
                self.a * y.b + self.b * y.a,
                self.a * y.c + self.b * y.b + self.c * y.a,
            )

        __rmul__ = __mul__

        def __truediv__(self, y):
            y = self.lift(y)
            a = Q(1) / y.a
            return self * J(a, -a * a * y.b, a * a * (a * y.b**2 - y.c))

        def __getitem__(self, i):
            return J(self.a[i], self.b[i], self.c[i])

    a, b, A, B, w, j, z0, n4, n2, n1, tau, r, s, *u = [
        J(x, y, Q(0)) for x, y in zip(data, step, strict=True)
    ]
    x, y, h12, z = H[:4]
    S0 = X**16 + part(H, HROWS)
    S = sum((x * X**i for i, x in zip(UROWS, u, strict=True)), J(S0))
    d = x - a
    f = y - b
    G = z - d * b - f * a
    chi = G - A * f - B * d + 2 * A * B
    c = h12 - w - d * a
    D = A * X**6 + B * X**5 + chi * X**3 + X**8
    J4 = a * X**2 + b * X + X**4
    T = d * X**10 + f * X**9 + G * X**7 + X**12
    for i in [6, 5, 3]:
        T = T + (S[i + 4] - ((T + w * D) * J4 + c * T)[i + 4]) * X**i
    P = T + j * D
    L = n4 * X**4 + n2 * X**2 + n1 * X
    sq = P * P
    U = J(*(m // S0 for m in (sq.a, sq.b, sq.c)))
    k = J(-1) / (sq - U * S0)[15]
    h = k * (U - U[0]) / 2 + z0
    R = 2 * S * h + tau * h * h - k * (P + L) * (P + L) + r * T + s * D
    return [*u, tau, *[R[i] for i in RROWS]]


def derivative(data, H):
    def unit(i):
        return [Q(i == j) for j in range(20)]

    jets = [series(data, unit(i), H) for i in range(20)]
    out, _ = chart(data, H, True)
    assert all([x.a for x in row] == out for row in jets)
    J = mat([[x.b for x in row] for row in jets]).transpose()
    U = mat([[J[i, j] for j in range(7, 20)] for i in range(13)])
    k = chart(data, H)[1][0]
    assert abs(U.det()) == abs(8 * k**3)
    return J


def verify():
    g = Random(60032)
    for _ in range(50):
        H = [Q(g.randint(-5, 5)) for i in range(7)]
        data = [Q(g.randint(-6, 6)) for i in range(20)]
        data[10] = Q(1)
        k = chart(data, H)[1][0]
        data[10] = Q(1 if k > 0 else -1)
        J = derivative(data, H)
        _, info = chart(data, H, True)
        k, h, T, D, P, S = info

        # Columns for the ten-plane, then the three-plane.
        def submatrix(indices, J=J):
            return mat([[J[i, j] for j in indices] for i in range(20)])

        def project(A, H=H):
            rows = A.tolist()
            return mat(
                rows[:8]
                + [
                    [
                        x - H[HROWS.index(i)] * z16
                        for x, z16 in zip(
                            rows[8 + RROWS.index(i)], rows[8], strict=True
                        )
                    ]
                    for i in HROWS
                ]
            )

        ten = submatrix(range(10, 20))
        three = submatrix((6, 11, 12))
        assert ten.rank() == 10 and three.rank() == 3 and project(three).rank() <= 1

        def move(indices):
            v = [Q(0)] * 20
            for j in indices:
                v[j] = Q(g.randint(-5, 5))
            return v

        for indices in [range(10, 20), (6, 11, 12), range(6, 20)]:
            v = move(indices)
            if 10 in indices:
                v[10] = data[10] * abs(v[10])
            step = series(data, v, H)
            du = part(v[13:], UROWS)
            dt, w = v[10], v[6]
            b = part(v[7:10], LOW)
            dZ = (
                2 * h * du
                + dt * h * h
                - 2 * k * P * b
                + v[11] * T
                + v[12] * D
                + 2 * w * (S + data[10] * h)
            )
            quadratic = 2 * w * (du + dt * h) - k * b * b
            assert [x.b for x in step] == v[13:] + [dt] + [dZ[i] for i in RROWS]
            assert [x.c for x in step] == [Q(0)] * 8 + [quadratic[i] for i in RROWS]
            if len(indices) < 14:
                assert all(x.c == 0 for x in step)
            for t in [Q(1, 2), Q(2)]:
                out, _ = chart(
                    [x + t * y for x, y in zip(data, v, strict=True)], H, True
                )
                assert out == [x.a + t * x.b + t * t * x.c for x in step]
    print(
        "A 50 rational chart inversions, ten-planes, three-planes and control derivatives PASS"
    )


if __name__ == "__main__":
    verify()
