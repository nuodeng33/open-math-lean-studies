"""A single exact modular rank check for all B/C pairs."""

import seven_head_jets as j

if not __debug__:
    raise RuntimeError("enable assertions")


def frame(z, x):
    p, dot = j.P, j.dot
    L = (x**4 + z[0] * x * x + z[1] * x) % p
    powers = [pow(x, i, p) for i in (6, 5, 4, 3, 2, 1)]
    H = (x**8 + dot(z[2:8], powers)) % p
    T = H * L % p
    V = [H, x**4 % p, x * x % p, x]
    U = [T, *V, 1]
    M = (T + dot(z[8:12], V)) % p
    D = (H + dot(z[12:15], V[1:])) % p
    F = (M * D + dot(z[15:20], U[:-1])) % p
    Q = (T + dot(z[20:25], U[1:])) % p
    Y = (Q * F + dot(z[25:31], U)) % p
    dM, dD, dQ = Q * D, Q * M, F
    dT = dM + Q * z[15] + dQ + z[25]
    dH = dM * z[8] + dD + Q * z[16] + dQ * z[20] + z[26] + dT * L
    dL = dT * H
    row = [dL * x * x, dL * x] + [dH * t for t in powers]
    for value, basis in [(dM, V), (dD, V[1:]), (Q, U[:-1]), (dQ, U[1:]), (1, U)]:
        row.extend([value * t for t in basis])
    assert len(row) == 31
    return Y, [v % p for v in row]


if __name__ == "__main__":
    j.frame = frame
    seed = 1
    z = []
    for i in range(31):
        seed = seed * 48271 % 2147483647
        z.append(seed % j.P)
    rows = j.jet_rows(z)
    rank = len(j.rref(rows)[1])
    assert rank == 23
    print("rank", rank)
    coeff = j.matmul(j.interpolation(31), j.differential(z))
    _, piv, det = j.rref(rows + [coeff[i] for i in [28, 26, 25, 24, 4, 2, 1, 0]])
    assert len(piv) == 31 and det == 253
    print("augmented rank", len(piv), "determinant", det)
    print("PASS")
