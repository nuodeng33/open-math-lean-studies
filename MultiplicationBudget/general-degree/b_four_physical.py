"""Exact physical-substitution spot checks for all four-row seeds.
The only argument is the path to b-four-seeds.json.
"""

import json
import sys
from pathlib import Path

from flint import fmpq as R
from flint import fmpq_poly as Poly

from b_three_check import equations, slots, weights

X = Poly([0, 1])


def trial(index, row):
    """Build Y using raw low rows, and multiply in Q[X] instead of the slot ring."""
    k, mu, du, mm, dm, rec = row
    u = R(mu + (-1 if index % 2 else 1) * du, 2**24)
    m = R(mm + (-1 if index % 3 else 1) * dm, 2**24)
    a = [1, -1, u, u][k]
    b = [u, u, 1, -1][k]
    sigma = -1 if m and index % 2 else 1
    L0 = R(index % 11 + 1, 5)
    om = sigma * m * L0
    q = a * L0**2
    r = sigma * b * L0**3
    assert max(abs(q) ** 3, abs(r) ** 2) == L0**6
    c = R(index % 17 - 8, 16)
    gamma = R((-1 if index % 5 < 2 else 1) * (index % 7 + 1), 4)
    x = [R(v, 10**18) for v in rec["x"]]
    t = x[-1]
    T = sigma * t / L0
    Z = T * (X**2 + c)
    U = gamma * T**2 * X
    tau = gamma**2 * T**3
    kap = -c * gamma**2 * T**4
    assert U**2 == tau * Z + kap
    yl = [R(((i + 3) * (index + 5)) % 23 - 11, 23) for i in range(33)]
    yl[32], yl[31], yl[30], yl[29] = 1, 0, 16 * c, gamma
    yl[27] = gamma * (om + 14 * c)
    yl[25] = gamma * (q + 13 * c * om + 91 * c**2)
    yl[23] = gamma * (r + 12 * c * q + 78 * c * c * om + 364 * c**3)
    Y = T**16 * Poly(yl)

    def slot(W, j):
        # Express W as a polynomial in Z plus U times another.
        K = j % 2
        V = Poly([W[i] for i in range(K, W.degree() + 1, 2)])
        A = V(X / T - c)
        return A[j // 2] / (gamma * T * T if K else 1)

    assert slot(Y, 32) == slot(Y, 29) == 1
    assert slot(Y, 31) == slot(Y, 30) == 0
    xi = m * t
    assert (slot(Y, 27), slot(Y, 25), slot(Y, 23)) == (xi, a * t * t, b * t**3)
    coeff = [slot(Y, j) for j in slots]
    for j, v, w in zip(slots, coeff, weights, strict=True):
        B = Poly(yl[j % 2 :: 2])(X - c)
        assert v == T**w * B[j // 2] / (gamma if j % 2 else 1)
    residual = equations(x[:11] + [xi], coeff + [tau, kap], False, R(1, 2), R(1, 3))

    g, r6, n4, n2, n0, lam, s, beta, v, r5, n1 = x[:11]
    d = R(-3, 2)
    e = (1 - 3 * v) / 2
    z = v + xi / 3 - e
    H = (Z**2 + z * U) * (Z**2 + Z + (v - z) * U) - z * (v - z) * U**2
    L = Z**2 + d * Z + e * U
    gh = g - slot(H * L, 8)
    A = r6 - slot(H * L, 6) - gh
    B = r5 - slot(H * L, 5) - v * gh
    H0 = H + lam * Z**2 + ((1 - d) * lam + A) * Z + ((v - e) * lam + B) * U
    K = H0 * L - lam * H
    G = K + gh * H
    for i, target in ((0, n0), (1, n1), (2, n2), (4, n4)):
        G += (target - slot(G, i)) * Z ** (i // 2) * (U if i % 2 else 1)
    # Changing K by a free term can affect J*D, so keep its exact low slots.
    h = z - e - v * d + 2 * d * e
    K0 = H * L + A * L * Z + B * L * U - h * lam * U * Z
    assert all(slot(K - K0, i) == 0 for i in range(3, 13) if i != 4)
    F, _ = divmod(Y, G)
    F -= slot(F, 0)
    W = Y - F * G
    W -= slot(W, 12) * K0
    W -= slot(W, 8) * H
    J = K0 + beta * L
    D = H + s * L
    J += slot(F - J * D, 16) * H
    D += slot(F - J * D, 14) * Z
    D += slot(F - J * D, 13) * U
    cut = slot(F - J * D, 12) * K0
    J += slot(F - J * D - cut, 10) * Z
    J += slot(F - J * D - cut, 9) * U
    cut += slot(F - J * D - cut, 8) * H
    E = F - J * D - cut
    for P, js, rs in [
        (W, (11, 10, 9, 7, 6, 5, 3), residual[:7]),
        (E, (11, 7, 6, 5, 3), residual[7:]),
    ]:
        for j, value in zip(js, rs, strict=True):
            P -= value * Z ** (j // 2) * (U if j % 2 else 1)
        assert P.degree() <= 4 and P[3] == 0
    return k, int(m == 0), int(t > 0), int(om < 0)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    rows = json.loads(Path(sys.argv[1]).read_text(encoding="ascii"))
    checks = [trial(i, row) for i, row in enumerate(rows)]
    assert {x[0] for x in checks} == set(range(4))
    assert {x[1:] for x in checks} == {
        (a, b, c) for a in (0, 1) for b in (0, 1) for c in (0, 1) if not (a and c)
    }
    print(len(rows), "physical substitutions and all 12 residuals passed")
