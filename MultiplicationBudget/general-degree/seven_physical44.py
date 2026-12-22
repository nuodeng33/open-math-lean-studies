"""Exact original-variable tests of projected targets and the literal seven products."""

import json
from pathlib import Path
from random import Random

from flint import fmpq as R
from flint import fmpq_poly as Poly

from seven_independent44 import C, D, K, P, S, projected_bound, weight


def rat(u):
    return R(u.numerator, u.denominator)


def check(path):
    from seven_three import projected

    seed = json.loads((path / "seven-three-seeds.json").read_text())
    rng = Random(447000212)
    X = Poly([0, 1])

    def free(q):
        return all(q[i] == 0 for i in range(45) if i not in (0, 1, 2, 4))

    count = 0
    for rec in seed:
        sig, eps = rec["q_sign"], rec["om_sign"]
        for sign in (-1, 1):
            for i in range(4):
                d = R(2 + i, 3)
                z = d * d
                c = rat(D / 22) * z * (-1) ** i
                gamma = sign * d**3
                depth = rat(C) * z
                a = R(rec["a"][i & 1], 256) / rat(K)
                p = R(rec["p"][i // 2], 256) * rat(P)
                s = R(rec["max"], 10**9) * (1 if i & 1 else R(1, 2))
                om = (-1) ** (i // 2) * a * depth
                T = eps * (-1 if om < 0 else 1) * s / depth
                Z = T * (X * X + c)
                U = gamma * T * T * X
                tau = gamma**2 * T**3
                rho = -c * tau * T
                assert U * U == tau * Z + rho
                L = {
                    j: rat(projected_bound(j)) * z ** weight(j) * rng.choice([-1, 1])
                    for j in S
                }
                L.update({40: p * depth**2, 37: sig * depth**2})
                Y = (X**2 + c) ** 22 + gamma * X * (
                    (X**2 + c) ** 20 + om * (X**2 + c) ** 19
                )
                Y += sum(
                    val * (X**2 + c) ** (j // 2) * (gamma * X if j & 1 else 1)
                    for j, val in L.items()
                )
                assert Y[43] == 0 and Y[41] == gamma
                assert Y[39] - 20 * c * gamma == om * gamma
                assert (
                    Y[37] - 19 * c * om * gamma - 190 * c * c * gamma
                    == sig * gamma * depth**2
                )
                ext = (
                    [eps * a, p]
                    + [L[j] * T ** weight(j) for j in S if j not in (40, 37)]
                    + [tau, rho]
                )
                assert len(ext) == 38 and om * T == eps * a * s
                x = [R(rng.randint(-10, 10), rng.randint(1, 7)) for _ in range(37)]
                # Use the recorded h,v to avoid off-box singular inputs at Omega=0.
                x[0], x[4] = [R(rec["center"][j], 10**16) for j in (0, 4)]
                x[5] = s
                t = R(rng.randint(1, 8), rng.randint(1, 9))
                x[21] = t * t
                f, g = projected(x, ext, sig, R)
                assert g != 0
                h, b, j, k, v = x[:5]
                d = -4 * h / 3
                e = (1 - 4 * v) / 3
                w = (v - e) * h + om * T / 4
                alpha, delta = (h + 1) / 2, (h - 1) / 2
                gate3 = (Z**2 + alpha * Z + (alpha * v - w) * U) * (
                    Z**2 + delta * Z + (w - delta * v) * U
                )
                H = Z**4 + h * Z**3 + v * U * Z**2 + w * U * Z
                assert free(gate3 - H)
                b0 = b - tau * v * e + d * h * h
                j0 = j - w * d + d * h * v
                lam = (e * b0 + d * j0 - d * h * w - k) / g
                gate4 = (
                    H + lam * Z**2 + (b0 + (h - d) * lam) * Z + (j0 + (v - e) * lam) * U
                ) * (Z**2 + d * Z + e * U)
                W = (
                    Z**6
                    + (h + d) * Z**5
                    + (v + e) * U * Z**4
                    + (w + h * e + v * d) * U * Z**3
                    + b * Z**3
                    + j * U * Z**2
                    + k * U * Z
                )
                assert free(gate4 - (d * h + lam) * H - W)
                basis = [W, H, Z**2, Z, U, 1]

                def lin(index, lo, hi, x=x, basis=basis):
                    return sum(x[index + l] * p0 for l, p0 in enumerate(basis[lo:hi]))

                M = W + lin(6, 1, 5)
                R0 = H + lin(10, 2, 5)
                N = lin(13, 1, 5)
                K0 = lin(17, 1, 5)
                gate5 = (M + N + t * (R0 + K0)) * (M - N + t * (R0 - K0))
                gate6 = (M + N - t * (R0 + K0)) * (M - N - t * (R0 - K0))
                B = (gate5 - gate6) / (4 * t)
                gate7 = ((gate5 + gate6) / 2 + x[22] * B + lin(23, 0, 6)) * (
                    B + lin(29, 0, 6)
                )
                pred = gate7 + x[35] * W + x[36] * H
                error = sum(
                    z0 * Z ** (k0 // 2) * (U if k0 & 1 else 1)
                    for k0, z0 in zip(S, f, strict=True)
                )
                assert free(pred - Y * T**22 - error)
                count += 1
    print(count, "exact projected physical checks passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check(Path(__file__).resolve().parent)
