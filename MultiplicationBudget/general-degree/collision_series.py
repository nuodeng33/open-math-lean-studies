"""Independent two-wall check by packed formal series and direct pencil projection.

Use python-flint. No inverse_jet import, numerical differentiation, or interpolation.
Coefficients in X, the conic coordinate w, and the differential parameter e
use indices i + 48*j + (48*7)*k. The surviving terms k <= 3 have j <= 2*k
and i <= 44, so neither of the two lower indices carries.
"""

from flint import nmod_mat, nmod_poly

if not __debug__:
    raise RuntimeError("enable assertions")
F = 1009


def poly(v):
    return nmod_poly(v, F)


X = poly([0, 1])
O = X**0
zero = poly([])
JUMP = 48 * 7
eps = X**JUMP


def pack(a):
    return sum((int(t) * X ** (48 * i) for i, t in enumerate(a)), zero)


def extract(s, k=0):
    return poly([s[48 * i + k * JUMP] for i in range(1 + 2 * k)])


def vector(s):
    return [int(s[i]) for i in range(43)]


def inv(x):
    return pow(int(x), -1, F)


def comb(coeffs, basis):
    return sum((v * w for v, w in zip(coeffs, basis, strict=True)), zero)


def matrix(data):
    return nmod_mat(data, F)


def run(z, escape):
    def program(p):
        a, b = p[:2]
        L = X**4 + a * X**2 + b * X
        H = X**8 + comb(p[2:8], [X**i for i in [6, 5, 4, 3, 2, 1]])
        T = H * L
        U = [H, X**4, X**2, X]
        V = [T, *U, O]
        M = T + comb(p[8:12], U)
        R = H + comb(p[12:15], U[1:])
        N = comb(p[15:19], U)
        if escape:
            K = comb(p[19:22], U[:3])
            t = p[22]
            A = M**2 - 2 * X * K - p[23] * K**2
            B = (M + t * R) ** 2 - N**2
            first = A + p[24] * (B - A)
            # Geometric series sufficient modulo e^4.
            v = inv(2 * t[0])
            r = 1 - 2 * v * t
            second = (B - A) * v * (1 + r + r**2 + r**3)
        else:
            K = comb(p[19:23], U)
            second = M * R - K * N
            first = (M + N) * (M - N) + p[23] * (R + K) * (R - K) + p[24] * second
        first += comb(p[25:31], V)
        second += comb(p[31:37], V)
        return first * second + comb(p[37:43], V), first, second, V, L

    point = [v * O for v in z]
    Y, P, G, V, L = program(point)
    T, H, *_ = V
    assert Y.degree() == 44 and Y[43] == 0 and Y[44] == 1
    columns = []
    for k in range(43):
        p = point[:]
        p[k] += eps
        result = program(p)[0]
        columns.append([int(result[i + JUMP]) for i in range(43)])
    J = matrix(columns).transpose()
    R = J.inv()
    assert int(J.det()) == (869 if escape else 435)
    prefix = matrix([vector(L * X**j) for j in [4, 2, 1]]).transpose()
    obs = matrix([R.tolist()[i] for i in [23, 2, 3]]) * prefix
    assert int(obs.det()) == (294 if escape else 371)
    old = [H, L, X**2, X]
    B = [H**2, H * X**2, H * X, L * X**2, L * X, X**3]
    basis = [*V, T**2, *[T * p for p in old], *B]
    tangents = matrix([R.tolist()[i] for i in [23, *range(8)]])

    def restriction(columns):
        return matrix(
            [
                a
                for v in V
                for a in (
                    tangents * matrix([vector(v * d) for d in columns]).transpose()
                ).tolist()
            ]
        )

    assert restriction(basis).rank() == 14
    assert restriction([O, P, G]).rank() == 0
    n = R.tolist()[23]
    assert int(n[3]) == (655 if escape else 806)
    a = 7 * inv(3) % F
    b = -Y[41] * inv(3) + n[6] * inv(n[3])
    c = -Y[42] * inv(3) + n[5] * inv(n[3])
    d = Y[39] * inv(4) - Y[42] * Y[41] * inv(6) + n[8] * inv(n[3])
    assert a * d != b * c
    # Here one univariate polynomial represents the parameter w.
    m = a * X + int(c)
    u = X * m
    v = -(int(b) * X + int(d))
    j = -inv(n[3]) * (int(n[8]) * m + int(n[6]) * u + int(n[5]) * v)
    direction = comb(
        [pack(e.coeffs()) for e in [m, u, v, j]], [X**i for i in [8, 6, 5, 3]]
    )
    p = point[:]
    target = Y + eps * direction
    for k in range(1, 4):
        delta = target - program(p)[0]
        coeffs = matrix(
            [
                [int(delta[JUMP * k + 48 * j + i]) for j in range(2 * k + 1)]
                for i in range(43)
            ]
        )
        correction = R * coeffs
        p = [
            v + eps**k * pack(row)
            for v, row in zip(p, correction.tolist(), strict=True)
        ]
    check = target - program(p)[0]
    assert all(check[i] == 0 for i in range(4 * JUMP))
    assert extract(p[23], 1).is_zero()
    d2, d3 = extract(p[23], 2), extract(p[23], 3)
    assert (d2.degree(), d3.degree()) == (4, 6)
    assert d2.gcd(d3) == X - z[2]

    # Rebuild all 3 square coefficients directly modulo the old space.
    rows = [*range(7), *range(8, 15), 16, 20, 24]
    solver = matrix([[int(v[i]) for v in basis] for i in rows]).inv()

    def coordinates(poly):
        ans = (solver * matrix([[int(poly[i])] for i in rows])).tolist()
        vals = [int(row[0]) for row in ans]
        assert comb(vals, basis) == poly
        return vals

    lam = (2 * z[22]) % F if escape else 0
    shift = (z[24] * (lam if escape else 1)) % F
    f, g = coordinates(P - shift * G), coordinates(G)
    m0, m1 = [comb(k[7:11], old) for k in (f, g)]
    vec0, vec1, vec2 = [coordinates(q)[11:] for q in (m0 * m0, 2 * m0 * m1, m1 * m1)]
    p0, A, B, C, D, K = [
        poly([i - 4 * u, j - 4 * v, k])
        for i, j, k, u, v in zip(vec0, vec1, vec2, f[11:], g[11:], strict=True)
    ]
    u, v = z[2] - 2 * z[0], z[3] - 2 * z[1]
    h = z[5] - z[1] * z[2] - z[0] * z[3] + 2 * z[0] * z[1]
    Delta = v * A - u * B
    n = v * C - u * D
    residual = B * C - A * D
    q1 = p0 * n * n - residual * Delta
    q2 = (2 * p0 * K - A * B) * Delta + 2 * h * p0 * residual
    assert q1.degree() == q2.degree() == 5
    assert q1.gcd(q2) == X * (X - lam)
    assert int(p0(lam)) == 169 and int(Delta(lam)) == 95 and h % F == 367
    if escape:
        assert B[0] == 563 and p0[0] == 0
    print(
        "input escape" if escape else "collision",
        "det",
        J.det(),
        "prefix",
        obs.det(),
        "conic gcd",
        d2.gcd(d3),
        "pencil gcd",
        q1.gcd(q2),
    )


if __name__ == "__main__":
    z = []
    seed = 1
    for i in range(43):
        seed = seed * 48271 % 2147483647
        z.append(seed % F)
    z[23] = 0
    for escape in [False, True]:
        run(z, escape)
    print("PASS")
