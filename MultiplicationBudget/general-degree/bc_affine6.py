"""Exact checks of the B and C five-planes in SURFACE-32.md."""

from random import Random

from flint import fmpq as Q
from flint import fmpq_mat as M
from flint import fmpq_poly as P

if not __debug__:
    raise RuntimeError("enable assertions")
X = P([0, 1])
I = [24, *range(22, 4, -1), 3]
HH = [14, 13, 12, 11, 10, 9, 7]
J = [30, 29, 28, 27, 26, 25, 23]
E = [4, 2, 1, 0]
R = Random(32250)


def random_scalar():
    return Q(R.randint(-8, 8), R.randint(1, 7))


def random_part(rows):
    return sum((random_scalar() * X**i for i in rows), P([]))


def rank(polys, rows=I):
    return M([[p[j] for p in polys] for j in rows]).rank()


def root(Y):
    S = X**16
    for i in reversed(range(16)):
        S += ((Y - S * S)[i + 16] / 2) * X**i
    return S


def high_chart(D, x, y, Y0):
    A, B = D[6], D[5]
    d = x - A / 2
    f = y - B / 2
    g = D[3] + A * f + B * d - 2 * A * B
    T = X**12 + d * X**10 + f * X**9 + g * X**7
    for i in (8, 6, 5, 3):
        T += ((Y0 - D * T * T)[20 + i] / 2) * X**i
    return T


def read(p):
    S = root(p)
    S -= S[0]
    t = (p - S * S)[15]
    assert t != 0
    return (
        [S[i] for i in (8, 6, 5, 4, 3, 2, 1)]
        + [t]
        + [(p - S * S)[i] / t for i in (16, 14, 13, 12, 8, 11, 10, 9, 7, 6, 5, 3)]
    )


def run(kind):
    S = X**16 + random_part(HH)
    Y0 = S * S
    x, y, z = S[14], S[13], S[11]
    A, B, q, d0, mu, beta = (random_scalar() for i in range(6))
    chi = 2 * z / 3 - A * y - B * x + 5 * A * B / 2
    D0 = X**8 + A * X**6 + B * X**5 + chi * X**3 + random_part(E[:-1])
    D = D0 + d0
    T = high_chart(D, x, y, Y0)
    assert T == high_chart(D0, x, y, Y0)
    G = T + random_part(E)
    n = random_part(E if kind == "B" else E[:-1])
    N = q * D + n
    P1 = G + N
    F = random_part(E)
    if kind == "B":

        def output(u, v):
            return D * (G * G - N * N) + P1 * (F + u) + (beta + v) * D

        columns = [*[P1 * X**i for i in E], D]
    else:

        def output(u, v):
            return D * (G * G - N * N + (mu + v) * D + F + u) + beta * G

        columns = [*[D * X**i for i in E], D * D]
    Y = output(P([]), Q(0))
    assert all(Y[i] == Y0[i] for i in J)
    assert rank(columns) == 5
    assert all(p.degree() <= 16 and not p[15] for p in columns)
    low, scalar = random_part(E), random_scalar()
    v = sum(
        (low[i] * p for i, p in zip(E, columns[:4], strict=True)), scalar * columns[4]
    )
    assert Y + v == output(low, scalar)
    assert Y - 3 * v == output(-3 * low, -3 * scalar)
    a, b, c = map(read, [Y, Y + v, Y - 3 * v])
    assert b[:8] == a[:8] and c == [4 * u - 3 * w for u, w in zip(a, b, strict=True)]


if __name__ == "__main__":
    for kind in "BC":
        for _ in range(100):
            run(kind)
        print(
            kind,
            "100 rational five-plane tests and exact physical-coordinate affinities PASS",
        )
