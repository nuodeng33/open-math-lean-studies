"""Rational checks for GEOMETRIC-44. Requires python-flint and SymPy."""

import sympy as sp
from flint import fmpq as Q
from flint import fmpq_mat as Mat
from flint import fmpq_poly as P

if not __debug__:
    raise RuntimeError("enable assertions")

X = P([0, 1])
I = X**0


def sq(A):
    assert A.degree() % 2 == 0 and A[A.degree()] == 1
    k = A.degree() // 2
    F = X**k
    for i in range(1, k + 1):
        F += X ** (k - i) * ((A - F * F)[2 * k - i] / 2)
    assert (A - F * F).degree() < k
    return F


def reduce_poly(B, basis):
    for v in basis:
        B -= v * B[v.degree()]
    return B


def residue(A, B):
    return (A % B)[B.degree() - 1]


def det(A, b, G, basis):
    # Only the first 14 drops of G can enter.
    J = A + 2 * b * G
    gg = (X**40 * G) // J
    return Mat([[(gg * f)[40 - i] for f in basis] for i in range(1, 7)]).det()


def sym(q):
    return sp.Poly.from_list(
        [sp.Rational(str(q[i])) for i in range(q.degree(), -1, -1)], gens=sp.Symbol("z")
    )


def check(alpha, beta, s, q, f, sg):
    L = X**4 + X**2 + X
    H = X**8 + 3 * X**6 + 4 * X**5 + X**3
    T = H * L
    U = Q(1)
    J = Q(2)
    h = Q(-4)
    m, n = Q(1), Q(3)
    k = m * X**2 + n * X
    K = U * X**2 + J * X
    S = H + s * L + alpha * k + beta * K + 3
    basis = [T, H, L, X**2, X, I]
    assert residue(S, L) == h
    M = T + 2 * S + 3 * L + X**2 - X
    D = q * S + f * L + k
    A = M * M - D * D
    Z = S * (A + 2 * T - X) + 3 * T - X**2
    Y = sq((Z**3) // S)
    b = Q(q * sg, 2)
    assert residue(Y, S * A) == -(q**2) * h / 2
    assert residue(Y * Y, S * A**3) == 0
    G = (sq(A * A + 4 * b * Y) - A) / (2 * b)
    assert G.degree() == 20 and (Y - G * (A + b * G)).degree() <= 23
    Gamma = -q * (L * k + (U * n + J * m) * X**3) - 5 * b**3 * (
        L * K + (h + 2 * U * J) * X**3
    )
    assert not reduce_poly(G - (S * M - b * S**2 + Gamma), basis)
    assert residue(G, S) == 0
    det0 = det(A, b, G, basis)
    t = X  # polynomial variable for the position
    p = q * q + b * t + t * t / 4
    d = q + alpha * p
    l = f * (1 + alpha * q) + q * t / 2
    R = f * (b + t / 4) + q * p / 2
    assert p * l - q * f * d == t * R
    g = s - beta
    F = (p * l * l - f * f * d * d) // t + 2 * g * R * d + 5 * b**3 * d * d
    assert F.degree() == 4 and F[4] == alpha * (g * q + 5 * b**3 * alpha) / 16
    assert F.gcd(p * d * t * F.derivative()).degree() == 0
    dd = p * d * d
    corr = (
        dd * (q * (U * n + J * m) + 10 * b**3 * U * J)
        + 2 * m * n * (b + t / 4) * d * d
        + 2 * h * beta * R * p * d
    )
    assert F.gcd(corr).degree() == 0
    # Multiply by p*d^2. Work with the ordinary X coefficients,
    # each an element of the algebra Q[t]/(F).
    v = [p * d * S[i] + p * l * L[i] + q * d * k[i] for i in range(9)]
    test = []
    for i in range(17):
        sq0 = sum(v[j] * v[i - j] for j in range(9) if 0 <= i - j <= 8)
        target = (D * D)[i] + (p - q * q) * (S * S)[i] - t * Gamma[i]
        test.append((sq0 - dd * target + int(i == 3) * t * corr) % F)
    for vec in basis:
        coef = test[vec.degree()]
        test = [a - coef * vec[i] for i, a in enumerate(test)]
    assert not any(test)
    nreal = sym(F).count_roots(-sp.oo, sp.oo)
    print("shape", alpha, beta, s, q, f, "sign", sg, "roots", nreal, "det", det0)
    return F, nreal, det0


for sg in (-1, 1):
    for q0 in (Q(1), -Q(1, 2)):
        F, n0, det0 = check(q0, Q(0), Q(0), Q(1), Q(0), sg)
        assert det0
        assert n0 == 0 if q0 == 1 else n0 >= 2
    check(Q(2, 3), -Q(3), Q(2), Q(3), Q(1, 4), sg)
