"""Genuine six-product B in the translated even-variable basis.

Slot 2i stands for Z^i, slot 2i+1 for E Z^i, E^2=tau Z+kappa.
The last unknown equals the normalized output coefficient G at slot 27.
"""

from fractions import Fraction as Q

slots = [j for j in range(28, 2, -1) if j not in (27, 4)]
weights = [(32 - i) // 2 if i % 2 == 0 else (29 - i) // 2 for i in slots] + [3, 4]
assert len(weights) == 26 and min(weights) == 2


def system(x, args, rat=Q, ret=False):
    g, r6, n4, n2, n0, lam, s, q, v, r5, n1, G27 = x
    tau, kappa = args[-2:]
    Y = [0] * 33
    Y[32], Y[29], Y[27] = 1, 1, G27
    for i, a in zip(slots, args[:-2], strict=True):
        Y[i] = a
    d = -rat(3, 2)
    e = (1 - 3 * v) * rat(1, 2)
    z = v + G27 * rat(1, 3) - e
    h = z - e - v * d + 2 * d * e

    def mul(k, A, B):
        def pairs(j):
            return range(max(0, j + 1 - len(B)), min(j + 1, len(A)))

        if k % 2:
            return sum(A[i] * B[k - i] for i in pairs(k))
        return (
            sum(A[i] * B[k - i] for i in pairs(k) if i % 2 == 0)
            + tau * sum(A[i] * B[k - i] for i in pairs(k) if i % 2)
            + kappa * sum(A[i] * B[k + 2 - i] for i in pairs(k + 2) if i % 2)
        )

    H = [0, 0, 0, z, 0, v, 1, 0, 1]
    L = [0, e, d, 0, 1]
    T = [mul(k, H, L) for k in range(13)]
    gh = g - T[8]
    A = r6 - T[6] - gh
    B = r5 - T[5] - gh * v
    Ho = H.copy()
    Ho[4], Ho[2], Ho[1] = lam, (1 - d) * lam + A, (v - e) * lam + B
    T[6] += A
    T[5] += B
    T[4] += A * d
    T[3] += A * e + B * d - h * lam
    T[2] += B * e * tau
    T[0] += B * e * kappa
    P = T.copy()
    for i in range(9):
        P[i] += gh * H[i]
    P[4], P[2], P[1], P[0] = n4, n2, n1, n0
    F = [0] * 21
    for k in range(20, 0, -1):
        F[k] = Y[k + 12] - mul(k + 12, F, P)
    W = [Y[k] - mul(k, F, P) for k in range(13)]
    R = W[12]
    W8 = W[8] - R * T[8]
    eq = [
        W[k] - R * T[k] - (W8 * H[k] if k <= 8 else 0) for k in (11, 10, 9, 7, 6, 5, 3)
    ]
    J = T.copy()
    D = H.copy()
    for k in range(5):
        J[k] += q * L[k]
        D[k] += s * L[k]
    p = F[16] - mul(16, J, D)
    for k in range(9):
        J[k] += p * H[k]
    D[2] += F[14] - mul(14, J, D)
    D[1] += F[13] - mul(13, J, D)
    w = F[12] - mul(12, J, D)
    J[2] += F[10] - mul(10, J, D) - w * T[10]
    J[1] += F[9] - mul(9, J, D) - w * T[9]
    wH = F[8] - mul(8, J, D) - w * T[8]
    eq += [
        F[k] - mul(k, J, D) - w * T[k] - (wH * H[k] if k <= 8 else 0)
        for k in (11, 7, 6, 5, 3)
    ]
    if ret:
        return eq, {
            "H": H,
            "L": L,
            "Ho": Ho,
            "T": T,
            "P": P,
            "J": J,
            "D": D,
            "F": F,
            "W": W,
            "R": R,
            "W8": W8,
            "w": w,
            "wH": wH,
            "h": h,
            "Y": Y,
            "z": z,
        }
    return eq


def check():
    import random

    from flint import fmpq
    from flint import fmpq_poly as poly

    r = random.Random(10034)

    def trial():
        return Q(r.randint(-4, 4), r.randint(1, 4))

    def q(v):
        return fmpq(v.numerator, v.denominator)

    for _ in range(55):
        xv = [trial() for i in range(12)]
        args = [trial() for j in range(24)]
        t, b, shift = trial() or 1, trial() or 1, trial()
        for c in (shift, 0):
            tau = b * b * t**3
            kappa = -c * b * b * t**4
            X = poly([0, 1])
            E = q(t * t * b) * X
            Z = q(t) * (X**2 + q(c))

            def phys(v, Z=Z, E=E):
                return sum(
                    (
                        q(a) * (Z ** (j // 2)) * (E if j % 2 else 1)
                        for j, a in enumerate(v)
                    ),
                    poly([]),
                )

            eq, data = system(xv, args + [tau, kappa], ret=True)
            H, L, Ho, T, P, J, D, F, W, Y = [
                phys(data[j])
                for j in ("H", "L", "Ho", "T", "P", "J", "D", "F", "W", "Y")
            ]
            assert Y - F * P == W

            def elim(P):
                return all(
                    P[j] == 0 for j in range(P.degree() + 1) if j not in (0, 1, 2, 4)
                )

            assert elim(Ho - H)
            assert elim(Ho * L - T - q(xv[5]) * H)
            assert elim(D - H)
            assert elim(P - T - P[8] / H[8] * H + T[8] / H[8] * H)
            assert elim(J - T - (J[8] - T[8]) / H[8] * H)
            res = F - J * D - q(data["w"]) * T - q(data["wH"]) * H
            wr = W - q(data["R"]) * T - q(data["W8"]) * H

            def test(res, ks, vs):
                aux = [0] * 13
                for j, v in zip(ks, vs, strict=True):
                    aux[j] = v
                assert elim(res - phys(aux))

            test(wr, [11, 10, 9, 7, 6, 5, 3], eq[:7])
            test(res, [11, 7, 6, 5, 3], eq[7:])
            quotient, remainder = divmod(Y, P)
            assert quotient == F + q(data["R"])
            assert remainder == W - q(data["R"]) * P
    print("55 exact translated-ring identities passed")


if __name__ == "__main__":
    check()
