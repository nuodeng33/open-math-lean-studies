"""Physical-coordinate checks for the signed degree-44 inverse.
Every proposal is tested at all four corners for both gamma signs.
"""

import sys
from itertools import product

from flint import fmpq as R
from flint import fmpq_poly as P

from seven_cone import equations
from seven_four_check import C0, C, D, H, N, S, envelope, insert, load, weight

X = P([0, 1])


def Q(z):
    return R(z.numerator, z.denominator)


def free(p):
    return p.degree() <= 4 and p[3] == 0


def test(row, id):
    k, a, b, l, r, rec = row
    count = 0
    for corner, (p, u0, sg) in enumerate(product([a, b], [l, r], [-1, 1])):
        m, u = R(p, 1024) / Q(C0), R(u0, 1024)
        aa, bb = ((1, u), (-1, u), (u, 1))[k]
        sig = -1 if (id + corner) % 3 == 0 else 1
        if k <= 1 and m == 0:
            sig = 1
        scale = R(4 + corner, 6)
        z = scale**2
        L = Q(C) * z
        gamma = sg * scale**3
        c = Q(D / 22) * z * (-1 if corner % 2 == 0 else 1)
        om, q, r0 = sig * m * L, aa * L**2, sig * bb * L**3
        assert max(abs(q) ** 3, abs(r0) ** 2) == L**6
        assert max(abs(om) * Q(C0), L) == L
        assert k == 2 or sig == (-1 if om < 0 else 1)
        assert k != 2 or sig == (-1 if r0 < 0 else 1)
        # Build raw coefficients first, then translate by substitution in X.
        coeff = [R(0)] * 45
        coeff[44], coeff[42], coeff[41] = 1, 22 * c, gamma
        coeff[39] = gamma * (om + 20 * c)
        coeff[37] = gamma * (q + 19 * c * om + 190 * c * c)
        coeff[35] = gamma * (r0 + 18 * c * q + 171 * c * c * om + 1140 * c**3)
        for j in H:
            sign = -1 if (id + corner * j + j // 2) % 3 == 0 else 1
            coeff[j] = sign * (Q(D) * z) ** weight(j) * (Q(N) * gamma if j % 2 else 1)
        Y = P(coeff)
        even = P(coeff[::2])(X - c)
        odd = P(coeff[1::2])(X - c) / gamma
        assert even[22] == 1 and even[21] == 0
        assert [odd[j] for j in (20, 19, 18, 17)] == [1, om, q, r0]
        x = [R(n, 10**17) for n in rec["center"]]
        t = R(rec["max"], 10**12) * (-1 if x[5] < 0 else 1)
        x[5] = t
        root = R(corner + 1, id % 5 + 2)
        x[21] = root * root
        T = sig * t / L
        U = gamma * T * T * X
        Z = T * (X * X + c)
        tau = gamma**2 * T**3
        rho = -c * gamma**2 * T**4
        assert U**2 == tau * Z + rho
        cap = abs(t) / Q(C)
        assert abs(tau) <= cap**3 and abs(rho) <= Q(D / 22) * cap**4
        active = {j: (odd if j % 2 else even)[j // 2] * T ** weight(j) for j in S}
        assert all(abs(active[j]) <= Q(envelope(j)) * cap ** weight(j) for j in H)
        arg = [m, u] + [active[j] for j in H] + [tau, rho]
        xx, theta = insert(x, arg, k)
        assert xx[5] == om * T and theta == [active[j] for j in S] + [tau, rho]
        residual, guard = equations(xx, theta, False, R)
        h, b0, j0, k0, v = xx[:5]
        d, e = -4 * h / 3, (1 - 4 * v) / 3
        w = h * (v - e) + om * T / 4
        assert guard == w - h * e - d * v + 2 * d * e and guard
        A, E = (h + 1) / 2, (h - 1) / 2
        gate3 = (Z**2 + A * Z + (A * v - w) * U) * (Z**2 + E * Z + (w - E * v) * U)
        H0 = Z**4 + h * Z**3 + v * U * Z**2 + w * U * Z
        assert free(gate3 - H0)
        B = b0 - tau * v * e + d * h * h
        J = j0 - d * w + d * h * v
        lam = (B * e + J * d - h * d * w - k0) / guard
        gate4 = (
            H0 + lam * Z**2 + (B + (h - d) * lam) * Z + (J + (v - e) * lam) * U
        ) * (Z**2 + d * Z + e * U)
        W = (
            Z**6
            + (h + d) * Z**5
            + (v + e) * Z**4 * U
            + (w + h * e + v * d) * Z**3 * U
            + b0 * Z**3
            + j0 * Z**2 * U
            + k0 * Z * U
        )
        assert free(gate4 - (d * h + lam) * H0 - W)

        def low(i, x=x, Z=Z, U=U):
            return x[i] * Z**2 + x[i + 1] * Z + x[i + 2] * U

        def up(i, x=x, H0=H0, low=low):
            return x[i] * H0 + low(i + 1)

        M = W + up(6)
        R0 = H0 + low(10)
        N0, K0 = up(13), up(17)
        gate5 = (M + N0 + root * (R0 + K0)) * (M - N0 + root * (R0 - K0))
        gate6 = (M + N0 - root * (R0 + K0)) * (M - N0 - root * (R0 - K0))
        diff = (gate5 - gate6) / (4 * root)
        F0 = (gate5 + gate6) / 2 + x[22] * diff + x[23] * W + up(24) + x[28]
        G0 = diff + x[29] * W + up(30) + x[34]
        gate7 = F0 * G0
        pred = gate7 + x[35] * W + x[36] * H0
        err = sum(
            (
                c0 * Z ** (i // 2) * (U if i % 2 else 1)
                for i, c0 in zip(S, residual, strict=True)
            ),
            P([]),
        )
        assert free(pred - Y * T**22 - err)
        count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    rows = load(sys.argv[1])
    count = sum(test(row, i) for i, row in enumerate(rows))
    assert count == 688
    print(count, "physical corner substitutions and all 36 residuals passed")
