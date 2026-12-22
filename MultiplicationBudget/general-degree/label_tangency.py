"""Negative and zero weight tests on four label walls. Requires python-flint and NumPy."""

import numpy as np
from flint import nmod_mat, nmod_poly

if not __debug__:
    raise RuntimeError("enable assertions")

p = 65537
X = nmod_poly([0, 1], p)
band = 64
t = X**band
low = [8, 6, 5, 3]


def mat(rows):
    return nmod_mat(rows.tolist() if isinstance(rows, np.ndarray) else rows, p)


def arr(A):
    return np.array(A.tolist(), dtype=np.int64)


def lin(z, i, V):
    return sum(x * z[j] for j, x in enumerate(V, i))


def chart(z, single):
    """Return the numerator and the common denominator, keeping z_23=0."""
    d, e, u, v, b6, w, b5, b3 = z[:8]
    H = X**8 + u * X**6 + v * X**5 + w * X**3
    T = (
        X**12
        + (u + d) * X**10
        + (v + e) * X**9
        + (w + u * e + v * d) * X**7
        + b6 * X**6
        + b5 * X**5
        + b3 * X**3
    )
    E = [H, X**4, X**2, X]
    V = [T, *E, X**0]
    M = T + lin(z, 8, E)
    R = H + lin(z, 12, E[1:])
    N = lin(z, 15, E)
    assert not z[23]
    if single:
        K = lin(z, 19, E[:3])
        M2 = M + z[22] * R
        A = M * M - 2 * X * K
        den = 2 * z[22]
        B = M2 * M2 - N * N - A
    else:
        K = lin(z, 19, E)
        A = M * M - N * N
        B = M * R - N * K
        den = X**0
    # B and G are already multiplied by den.
    F = A + z[24] * B + lin(z, 25, V)
    G = B + den * lin(z, 31, V)
    Y = F * G + den * lin(z, 37, V[:2] if len(z) == 39 else V)
    if len(z) == 39:
        return Y, den
    D = T + lin(z, 43, V[1:])
    Z = Y * D + den * (z[48] * A + z[50] * H) + z[49] * B
    return Z, den


def run(single, N, answer):
    # N active outputs. Use N+16 coefficients for the square minor.
    n = N + 16
    active = [i for i in range(N) if i != 23]
    slots = [i for i in range(3, N + 4) if i != 4]
    state = 1
    z = []
    for _ in range(N):
        state = 48271 * state % 2147483647
        z.append(X**0 * (state % p))
    z[23] = X * 0
    p0, den0 = chart(z, single)
    deninv = pow(int(den0[0]), -1, p)
    Y = p0 * deninv
    target = Y + X**8 * t + X**6 * t**3 + X**5 * t**7

    def error(z, Y):
        Z, den = chart(z, single)
        return Z - den * Y

    def derivative(z, Y, m):
        # D[j] has one row per active input, one column per output.
        perturbation = t ** (2 * m)
        nominal = error(z, Y)
        series = []
        for i in active:
            q = z.copy()
            q[i] += perturbation
            diff = error(q, Y) - nominal
            series.append(
                [[int(diff[band * (2 * m + j) + k]) for k in slots] for j in range(m)]
            )
        return np.array(series, dtype=np.int64).transpose(1, 0, 2)

    D0 = derivative(z, Y, 1)[0]
    inv = arr(mat(D0[:, 1:]).inv())
    for i in range(1, n):
        y = error(z, target)
        b = np.array([int(y[band * i + j]) for j in slots[1:]], dtype=np.int64)
        step = -b @ inv % p
        shift = t**i
        for j, x in zip(active, step, strict=True):
            z[j] += shift * int(x)
        val = (int(y[band * i + 3]) + int(step @ D0[:, 0])) * deninv % p
        target += shift * X**3 * val
    y = error(z, target)
    assert not any(y[band * i + j] for i in range(n) for j in slots)
    Ds = derivative(z, target, n)
    assert np.array_equal(Ds[0], D0)
    k = np.zeros((n, N), dtype=np.int64)
    k[0, 0] = 1
    for i in range(n):
        rhs = -sum(Ds[j] @ k[i - j] for j in range(i + 1)) % p
        k[i, 1:] = inv @ rhs % p
        assert not np.any(sum(Ds[j] @ k[i - j] for j in range(i + 1)) % p)

    y = [nmod_poly([int(target[band * i + j]) for i in range(n)], p) for j in low]
    cols = []
    for j in low:
        h = nmod_poly(k[:, slots.index(j)].tolist(), p)
        for q in [X**0, *y]:
            basis = h * q
            cols.append([int(basis[i]) for i in range(n)])
    h = nmod_poly(k[:, slots.index(7)].tolist(), p) * y[0]
    cols.append([int(h[i]) for i in range(n)])
    cols.extend(k[:, slots.index(j)].tolist() for j in slots if j not in low)
    assert len(cols) == n + 1
    det = int(mat(cols[:-1]).det())
    assert det == answer
    print(
        "degree", N + 5, "wall", "X" if single else "collision", "size", n, "det", det
    )


if __name__ == "__main__":
    for N, answers in [(39, (51897, 38604)), (51, (15763, 50495))]:
        for single, answer in enumerate(answers):
            run(single, N, answer)
