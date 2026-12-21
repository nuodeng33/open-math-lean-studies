"""Algebraic independence certificate for the three centered charts.

Standard-library Python. The output variables are represented by evaluations at 0,...,r-2.
This gives an invertible affine change over F_1009 for r=32,44,56.
"""

from itertools import combinations

if not __debug__:
    raise RuntimeError("enable assertions")

P = 1009
Z = [
    587,
    877,
    808,
    182,
    238,
    181,
    86,
    818,
    39,
    94,
    335,
    437,
    626,
    483,
    267,
    161,
    697,
    741,
    32,
    114,
    456,
    394,
    895,
    7,
    19,
    521,
    423,
    434,
    672,
    592,
    174,
    744,
    763,
    964,
    793,
    286,
    322,
    0,
    0,
    0,
    0,
    0,
    0,
]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True)) % P


def transpose(a):
    return list(zip(*a, strict=True))


def matmul(a, b):
    bt = transpose(b)
    return [[dot(row, col) for col in bt] for row in a]


def rref(a):
    mat = [list(row) for row in a]
    pivot, determinant = [], 1
    for j in range(len(mat[0])):
        i = len(pivot)
        match = next((k for k in range(i, len(mat)) if mat[k][j] % P), None)
        if match is None:
            continue
        if i != match:
            mat[i], mat[match] = mat[match], mat[i]
            determinant *= -1
        determinant = determinant * mat[i][j] % P
        inv = pow(mat[i][j], -1, P)
        mat[i] = [x * inv % P for x in mat[i]]
        for k in range(len(mat)):
            if k != i and mat[k][j]:
                t = mat[k][j]
                mat[k] = [(u - t * v) % P for u, v in zip(mat[k], mat[i], strict=True)]
        pivot.append(j)
        if len(pivot) == len(mat):
            break
    return mat, pivot, determinant


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def inverse(a):
    n = len(a)
    mat, pivot, det = rref([u + v for u, v in zip(a, identity(n), strict=True)])
    assert pivot == list(range(n))
    return [row[n:] for row in mat], det


def interpolation(n):
    return inverse([[pow(i, j, P) for j in range(n)] for i in range(n)])[0]


def frame(z, x):
    """Evaluate the centered charts of CUBIC-LINE, differentiating from the output backwards."""
    n = len(z)
    L = (x**4 + z[0] * x**2 + z[1] * x) % P
    powers = [pow(x, i, P) for i in (6, 5, 4, 3, 2, 1)]
    H = (x**8 + dot(z[2:8], powers)) % P
    T = H * L % P
    V = [H, x**4 % P, x * x % P, x]
    U = [T, *V, 1]
    M = (T + dot(z[8:12], V)) % P
    R = (H + dot(z[12:15], V[1:])) % P
    N0 = dot(z[15:19], V)
    if n == 31:
        F = (M * M - N0 * N0 + dot(z[20:25], U[:5])) % P
        G = (R + z[19]) % P
        Y = (F * G + dot(z[25:31], U)) % P
        dM, dR, dN = 2 * M * G, F, -2 * N0 * G
        dT = dM + G * z[20] + z[25]
        dH = dM * z[8] + dR + dN * z[15] + G * z[21] + z[26] + dT * L
        dL = dT * H % P
        row = [dL * x * x, dL * x] + [dH * h for h in powers]
        for value, basis in ((dM, V), (dR, V[1:]), (dN, V)):
            row.extend(value * v for v in basis)
        row.extend([F, *[G * v for v in U[:5]], *U])
        assert len(row) == n
        return Y, [v % P for v in row]
    K = dot(z[19:23], V)
    A = (M * M - N0 * N0 + z[23] * (R * R - K * K)) % P
    B = (M * R - N0 * K) % P
    if n == 43:
        F = (A + z[24] * B + dot(z[25:31], U)) % P
        G = (B + dot(z[31:37], U)) % P
        Y = (F * G + dot(z[37:43], U)) % P
        dA = G
        dB = (F + z[24] * G) % P
        dT0 = G * z[25] + F * z[31] + z[37]
        dH0 = G * z[26] + F * z[32] + z[38]
        tail = [G * B, *[G * x0 for x0 in U], *[F * x0 for x0 in U], *U]
    else:
        assert n == 55
        old = [*U[:-1][::-1], B, A]
        F = (A + dot(z[24:30], old[:6])) % P
        G = (B + dot(z[30:35], old[:5])) % P
        pair = F * G % P
        left = (pair + dot(z[35:42], old)) % P
        right = (T + dot(z[42:46], old[:4])) % P
        Y = (left * right + dot(z[46:55], old + [pair, 1])) % P
        dF, dG = G * (right + z[53]) % P, F * (right + z[53]) % P
        dA = (dF + right * z[41] + z[52]) % P
        dB = (dG + z[29] * dF + right * z[40] + z[51]) % P
        dT0 = dF * z[28] + dG * z[34] + right * z[39] + left + z[50]
        dH0 = dF * z[27] + dG * z[33] + right * z[38] + left * z[45] + z[49]
        tail = []
        for value, basis in (
            (dF, old[:6]),
            (dG, old[:5]),
            (right, old),
            (left, old[:4]),
        ):
            tail.extend(value * x0 for x0 in basis)
        tail.extend(old + [pair, 1])

    dM = (2 * M * dA + dB * R) % P
    dR = (2 * z[23] * R * dA + dB * M) % P
    dN = (-2 * N0 * dA - dB * K) % P
    dK = (-2 * z[23] * K * dA - dB * N0) % P
    dT = (dM + dT0) % P
    dH = (dM * z[8] + dR + dN * z[15] + dK * z[19] + dH0 + dT * L) % P
    dL = dT * H % P
    row = [dL * x * x, dL * x] + [dH * q for q in powers]
    for value, basis in ((dM, V), (dR, V[1:]), (dN, V), (dK, V)):
        row.extend(value * u for u in basis)
    row.append(dA * (R * R - K * K))
    row.extend(tail)
    assert len(row) == n
    return Y, [v % P for v in row]


def differential(z):
    return [frame(z, x)[1] for x in range(len(z))]


def jet_rows(z):
    N = len(z)
    degree = {31: 6, 43: 9, 55: 11}[N]
    inv, det = inverse(differential(z))
    print("evaluation Jacobian determinant", det)
    first_low = matmul(inv[2:4], [[pow(x, j, P) for j in (3, 5, 6)] for x in range(N)])
    assert len(rref(first_low)[1]) == 2
    first = interpolation(degree + 1)
    second = interpolation(2 * degree - 1)
    rows = [identity(N)[i] for i in [0, 1, 2, 3, 5]]
    for directions in [(3,), (5,), (6,), *combinations([3, 5, 6], 2)]:
        output_step = [sum(pow(x, i, P) for i in directions) % P for x in range(N)]
        v = [dot(row, output_step) for row in inv]
        # A line in parameter space has output degree at most six, nine or eleven.
        quadratic = [
            dot(
                first[2],
                [
                    frame([(u + j * d) % P for u, d in zip(z, v)], x)[0]
                    for j in range(degree + 1)
                ],
            )
            for x in range(N)
        ]
        w = [-dot(row, quadratic) % P for row in inv]
        # z+t v+t^2 w now gives an output line modulo t^3.
        tables = [
            differential([(u + j * d + j * j * h) % P for u, d, h in zip(z, v, w)])
            for j in range(2 * degree - 1)
        ]
        by_entry = [[list(values) for values in zip(*rr)] for rr in zip(*tables)]
        J1, J2 = [
            [[dot(weights, entry) for entry in rr] for rr in by_entry]
            for weights in second[1:3]
        ]
        Q = matmul(J1, inv)
        assert [
            (a - 2 * b) % P for a, b in zip([dot(r, v) for r in J1], quadratic)
        ] == [0] * N
        R = [[(a - b) % P for a, b in zip(u, v0)] for u, v0 in zip(matmul(Q, J1), J2)]
        if len(directions) == 1:
            rows.extend([[-a % P for a in row] for row in matmul(inv[2:4], J1)])
        rows.extend(matmul(inv[2:4], R))
    return rows


def certify(z):
    n = len(z)
    print("degree", n + 1)
    rows = jet_rows(z)
    _, pivot, det = rref(rows)
    print("jet rows", len(rows), "rank", len(pivot))
    print("columns", pivot)
    if len(pivot) == len(rows):
        print("minor", det)
    expected = 21 if n == 31 else 23
    assert len(rows) == 23 and len(pivot) == expected and det
    coeff = matmul(interpolation(n), differential(z))
    indices = [n - 3, *range(n - 5, 23, -1), 4, 2, 1, 0]
    _, pivot, det = rref(rows + [coeff[i] for i in indices])
    print("additional coefficient rows", indices)
    print("augmented rank", len(pivot))
    if len(pivot) == n:
        print("determinant", det)
    assert len(pivot) == expected + len(indices) and det


if __name__ == "__main__":
    seed = 1
    source = []
    for _ in range(55):
        seed = seed * 48271 % 2147483647
        source.append(seed % P)
    certify(source[:31])
    certify(Z)
    certify(source)
    print("PASS")
