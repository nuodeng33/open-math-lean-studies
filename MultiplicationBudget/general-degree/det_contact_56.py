"""Checks in truncated Q[e][X] for DETERMINANT-CONTACT-56. No use of the shape seeds.
Requires python-flint. Uses the exact Laurent polynomial container.
"""

from angular_laurent import Q, X
from angular_laurent import Series as E

if not __debug__:
    raise RuntimeError("enable assertions")
N = 5
t = E({1: X**0})


def cut(f):
    return f.terms(N)


def root(y, n):
    u = E(X**n)
    for j in range(n - 1, -1, -1):
        u += cut(y - u * u).coeff(j + n) * X**j / 2
    return cut(u)


def divide(y, d, j):
    q = E()
    for i in range(max((p.degree() for p in y.z.values()), default=-1) - j, -1, -1):
        q += cut(y - q * d).coeff(i + j) * X**i
    return cut(q)


def compare(c, u, d):
    assert (c - u).order() >= d


def run(j, kind):
    r = Q(j + 2)
    theta = Q(-j - 3)
    s = Q(j + 8)
    k = Q(4, 7)
    # Nonconstant shape coefficients to check changes of the moving lift.
    o = E(j + 1) + t * 3
    p = E(1 - j) + t * 2
    alpha = E(1 + j) + t + 2 * t**2
    beta = E(-4) + 3 * t + t**2
    invrho = E(Q(j + 4, 3)) - t + 4 * t**3
    S = X**7 - 2 * X**5 + j * X**4 + X + 5
    A = 3 * X**6 + j * X**5 + 2 * X**4 - 2 * X**3 + X**2 + 1
    base = S**2 + A
    Z = S - Q(1) / (2 * r)
    old = E(2 * X**2 + X - 1)
    if kind < 2:
        old += E((j + 3) * X**3)
    if kind == 0:
        old += E(5 * X**4)
    b4 = old.coeff(4) - t * old.coeff(3)
    low = E(X**5) + p * t * X**6 + o * t**2 * (2 * X**7 + X**8 * t)
    D = old - t * invrho * b4 * low
    M = E(S + r * A - Q(1) / (4 * r)) + old * r
    M += t * alpha * X**8 + t**2 * beta * X**9 - t**3 * beta * X**10
    h = 2 * X**6 - 5 * X**5 + j * X**3 + X**2 + 4
    R = cut((M / r) + Z**2 - D + t**5 * h / s)
    P = cut(R**2 + k * (M**2 - R) + X**11 + theta - 3 * X**6)
    I = cut(R * theta * M + M**2 * Q(6, 7) + R * 2 + X**11 - 3 * X**9 + X**5 + 1)
    for i in range(6):
        P += t**i * ((3 * i + j) * X ** (12 + i))
        I += t**i * ((1 + 2 * i) * X ** (12 + i))
    Y = cut(P**2 - I * 2 * Z + E(h) - t**5 * (I**2) / s)
    W = root(Y, 28)
    T = root(W, 14)
    U = root(T, 7)
    assert T[0] == base and U[0] == S
    B = cut(T - U**2)
    C = divide(cut(Y - W**2) / 2, T, 14)
    DQ = divide(C, U, 7)
    a, b, c, d = B.coeff(6), B.coeff(5), DQ.coeff(6), DQ.coeff(5)
    H = a * d - b * c
    G = c * B.coeff(4) - a * DQ.coeff(4)
    J = c * B.coeff(3) - a * DQ.coeff(3)
    assert a[0][0] and c[0][0]
    # Direct checks of the coefficient comparison before division by the unit.
    for i in [6, 5, 4, 3]:
        L = D.coeff(i) - D.coeff(7) * U.coeff(i) - D.coeff(8) * U.coeff(i - 1)
        compare(DQ.coeff(i) + theta * r * (L + B.coeff(i)), E(), min(i, 5))
    z0 = D.coeff(4) - t * D.coeff(3)
    compare(H - theta * r * t * invrho * a * z0, E(), min(5, z0.order() + 2))
    compare(G - t * J - theta * r * a * z0, E(), min(4, z0.order() + 2))
    if kind == 2:
        assert H.order() >= 5 and G.order() >= 4 and J.order() >= 3
        # Directly extract the first nonzero coefficient at both vanishing readouts.
        u, v = alpha[0][0], beta[0][0]
        h1 = theta * Q(3) / (4 * r) + theta * r * k / 2 - Q(6, 7)
        rem = I[0] ** 2 % W[0]
        coeff = a[0][0] * h1 * v * (-2 * v + (v - 4 * u + 2) * invrho[0][0])
        coeff += (
            d[0][0] * h[6]
            - c[0][0] * h[5]
            + (b[0][0] * rem[27] - a[0][0] * rem[26]) / 2
        ) / s
        diff = (H - t * invrho * (G - t * J))[5][0] - coeff
        assert diff == 0, (diff, coeff)
    print("case", j, "regime", kind, "orders of H,G,J", H.order(), G.order(), J.order())


if __name__ == "__main__":
    for j in [-1, 1, 3]:
        for i in range(3):
            run(j, i)
    print("PASS")
