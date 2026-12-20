"""SMALL-TAIL. Exact prefix, both Jacobian blocks and gate guards."""

from flint import fmpq as Q
from flint import fmpq_mpoly_ctx

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")

ring = fmpq_mpoly_ctx.get(
    (
        "r0",
        "r1",
        "r2",
        "r3",
        "r4",
        "V",
        "U",
        "d",
        "f",
        "J",
        "x",
        "y",
        "c",
        "z",
        "a0",
        "A",
        "B",
        "chi",
    )
)
r0, r1, r2, r3, r4, V, U, d, f, J, x, y, c, z, a0, A, B, chi = ring.gens()
zero, one = ring.constant(0), ring.constant(1)


def mul(a, b):
    h = [zero] * (len(a) + len(b) - 1)
    for i, s in enumerate(a):
        for j, t in enumerate(b):
            h[i + j] += s * t
    return h


def remainder(h, p):
    assert p[-1] == one
    r = list(h)
    while len(r) >= len(p):
        c0 = r.pop()
        n = len(r) + 1 - len(p)
        for j in range(len(p) - 1):
            r[n + j] -= c0 * p[j]
    return r


def det(a):
    n = len(a)
    if n == 1:
        return a[0][0]
    return sum(
        (-1) ** j * h * det([row[:j] + row[j + 1 :] for row in a[1:]])
        for j, h in enumerate(a[0])
        if h
    )


def differential():
    # E = T^2 mod S + omega Z, at e=0. Set only T0,...,T4 to zero.
    g0 = z - x * f - y * d + 2 * d * f
    P = [a0, z, c, y, x, zero, one]
    S = [zero] * 10 + P
    T = [r0, r1, r2, r3, r4, V, U, g0, J, f, d, zero, one]
    E = remainder(mul(T, T), S)
    at = {i: 0 for i in range(5)}
    assert all(not E[j].subs(at) for j in range(10))
    low = [E[5] - B * E[8], E[6] - A * E[8], E[7], E[3] - chi * E[8], E[9]]
    low_jac = [[g.derivative(j).subs(at) for j in range(5)] for g in low]
    assert det(low_jac) == -chi * (2 * V) ** 5

    C = remainder(T[5:], P)
    assert C == [V, U - a0, g0 - z, J - c, f - y, d - x]
    assert C[2] == 2 * C[4] * C[5] + y * C[5] + x * C[4]
    C2 = remainder(mul(C, C), P)
    assert [g.subs(at) for g in E[10:]] == C2
    # The last column differentiates with respect to omega and is
    # multiplied by omega. The root equation gives omega Z = -C^2 mod P.
    block = [[g.derivative(i) for i in range(5, 10)] + [-g / 2] for g in C]
    assert det(block) == (d - x) * (f - y)
    for i in range(6):
        col = [row[i] for row in block]
        actual = [g.derivative(5 + i) if i < 5 else -g for g in C2]
        assert [2 * g for g in remainder(mul(C, col), P)] == actual
    print("Original low and high blocks, including the scaled omega column, passed.")


def guards():
    a, b = x - d, y - f
    g0 = z - a * f - b * d
    mu = c - a * d
    h6, h5 = a0 - b * f - d * mu, -a * g0 - f * mu
    h3 = -g0 * mu - a * h5 - b * h6
    D, E, F = x - 2 * a, y - 2 * b, z - 2 * a * y - 2 * b * x + 6 * a * b
    p, v, h = U - h6 - J * D, V - h5 - J * E, -h3 - J * F
    k = h - (y - 3 * b) * p - (x - 3 * a) * v
    m = 2 * p * v
    AA, BB, CC = D * m + k * p, E * m + k * v, F * m + k * h
    assert g0 * m**2 == m * (CC + AA * f + BB * d) - 2 * AA * BB

    def pivot(s, t):
        return m * CC - AA * t - BB * s + 2 * s * t

    left = pivot(m * a, m * b)
    right = pivot(m * d - AA, m * f - BB)
    # First point has omega Z15=-6, second has Z15=0. Both have Z11=0.
    for j, data in [
        (1, [-2, -2, -5, 7, 13, 33, 19]),
        (Q(-1, 2), [1, 1, 4, -2, 4, 12, 4]),
    ]:
        pt = {5: 1, 6: 0, 7: 1, 8: 1, 9: j, 10: 0, 11: 0, 12: 0, 13: 0, 14: 0}
        for pol, value in zip((p, v, h, k, CC), data[:5]):
            assert pol.subs(pt) == value
        assert left.subs(pt) == (m * data[5]).subs(pt)
        assert right.subs(pt) == (m * data[6]).subs(pt)
    print("Gate determinants and two witnesses on P=X^6 passed.")


if __name__ == "__main__":
    differential()
    guards()
