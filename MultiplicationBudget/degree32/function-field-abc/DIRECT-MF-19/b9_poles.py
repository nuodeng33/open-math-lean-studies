"""Exact chart identities for B9-POLES. All expansions are in ordinary X."""

import sympy as s

A, B, k, l, chi, v4, v2, v1, v0, a, lam = s.symbols("A B k l chi v4 v2 v1 v0 alpha lam")
q = s.symbols("q:11")
n = s.symbols("n:7")
h = chi - A * l - B * k + 2 * k * l
p = A - 2 * k
b = B - 2 * l
V = [v0, v1, v2, chi, v4, B, A, 0, 1]
U = [0, B - l, A - k, 0, 1]
J = [lam, l, k, 0, 1]


def cv(x, y, d):
    return sum(t * y[d - i] for i, t in enumerate(x) if 0 <= d - i < len(y))


P = [cv(V, J, i) + (n[i] if i <= 6 else 0) for i in range(13)]
Q = list(q) + [a * h, 0]
D = [t - (v0 if i == 0 else 0) - (a * U[i] if i <= 4 else 0) for i, t in enumerate(V)]
G = [Q[i] + v0 * P[i] + a * cv(U, P, i) - a * cv(D, D, i) for i in range(13)]
G1 = [t - G[12] * P[i] for i, t in enumerate(G)]
R = [G1[i] - cv(D, [0, G1[9], G1[10]], i) for i in range(9)]
S = [cv(D, [0, l, k, 0, 1], i) - P[i] for i in range(9)]
F = n[6]
W = n[5]
H = n[3] - l * F - k * W
Psi = (v4 - A**2) * Q[11] + B * Q[10] + A * Q[9] - Q[7]
assert s.expand(R[7] + Psi - a * H) == 0
assert (
    s.expand(
        P[3]
        - k * P[5]
        - l * (P[6] - 2 * k * P[8])
        - (2 * A * k * k * l - B * l * l - chi * k * k)
        - H
        - lam * h
    )
    == 0
)
for i, c, ss, r in zip(
    (6, 5, 3), (A, B, chi), (F, W, n[3] - Q[11]), (p, b, l * p + k * b + 2 * p * b + h)
):
    assert s.expand(S[i] - c * S[8] + ss) == 0
    assert s.expand(R[i] - c * R[8]).coeff(a, 3).expand() == s.expand(r)
for row, main in zip((G[12], G1[10], G1[9]), (2, 2 * p, 2 * b)):
    assert s.expand(row).coeff(a, 2) == s.expand(main)
    assert s.degree(row, a) <= 2
print("Primary row, theta identity, s and projected alpha poles OK")
