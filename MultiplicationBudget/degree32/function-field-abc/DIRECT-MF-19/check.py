"""Exact rational check of the two limiting A systems. Run python -B check.py."""

from pathlib import Path

from sympy import Matrix, Poly, eye, symbols
from sympy import Rational as Q


def system(sign):
    x = symbols("T0 T1 T2 T3 T4 T5 T6 T8 f d w")
    *_, u, f, d, w = x
    T = [*x[:7], 2 * d * f, u, f, d, 0, 1]
    R = [sum(T[j] * T[i - j] for j in range(13) if 0 <= i - j <= 12) for i in range(16)]
    R[15] += w
    R[14] += sign * w
    p = T[6] - f * f + d**3 - 2 * d * u
    v = T[5] - d * d * f - 2 * f * u
    h = T[3] - f**3 + 2 * d**3 * f - 6 * d * f * u
    k = h - 3 * f * p - 3 * d * v
    a, b, c = R[6] - 2 * d * R[8], R[5] - 2 * f * R[8], R[3] - 6 * d * f * R[8]
    rows = [*R[9:16], R[7], 2 * v * a - R[8] * k, p * b - v * a, p * c - h * a]
    # Scale flag slots by m=2pv. Clear the square of m in each guard.
    m = 2 * p * v
    A, B, C = 2 * d * m + p * k, 2 * f * m + v * k, 6 * d * f * m + h * k

    def guard(i, j):
        return m * C - A * j - B * i + 2 * i * j

    guards = [w, f, p, v, k, guard(d * m - A, f * m - B), guard(-d * m, -f * m)]
    return x, [Poly(z, *x) for z in rows + guards]


def norm(M):
    return max(sum(map(abs, M.row(i))) for i in range(M.rows))


def check(sign, data):
    x, polys = system(sign)
    n = len(x)
    z = Matrix([Q(t, 10**75) for t in data.split()])
    assert len(z) == n

    def value(P):
        return P.eval(dict(zip(x, z)))

    def bound(P, k):
        return (
            sum(
                abs(c) * sum(m) * (sum(m) - k + 1) * M ** max(0, sum(m) - k)
                for m, c in P.terms()
            )
            if k == 2
            else sum(abs(c) * sum(m) * M ** max(0, sum(m) - 1) for m, c in P.terms())
        )

    J = Matrix([[value(P.diff(t)) for t in x] for P in polys[:n]])
    B = J.inv()
    assert B * J == eye(n)
    r = Q(1, 10**45)
    M = 1 + max(map(abs, z))
    assert norm(B * Matrix(list(map(value, polys[:n])))) < r / 3
    assert norm(B) * max(bound(P, 2) for P in polys[:n]) * r < Q(1, 3)
    for i, P in enumerate(polys[n:]):
        assert abs(value(P)) > r * bound(P, 1)
        if i == 0:
            assert value(P) > 0
    print(
        "Z14 =", sign, " verified: simple real zero, w>0, both circuit guards nonzero"
    )


if __name__ == "__main__":
    assert __debug__
    for sign, data in zip(
        [1, -40],
        Path(__file__).with_name("points.txt").read_text().splitlines(),
        strict=True,
    ):
        check(sign, data)
