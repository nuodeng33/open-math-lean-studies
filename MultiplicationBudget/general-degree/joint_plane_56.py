"""Integer determinants for the common third-space limit of 48, 54 and 56.

Use python-flint.  The first test is symbolic in all prefix coefficients.
The second uses integer polynomials, including the full readout directions.
"""

from fractions import Fraction

from flint import fmpz_mat, fmpz_mpoly_ctx, fmpz_poly

if not __debug__:
    raise RuntimeError("enable assertions")


def prefixes():
    ring = fmpz_mpoly_ctx.get(
        ("x", "t", "b", "a", "d", "e", "l", "k", "h8", "h7", "h6", "h5", "r")
    )
    x, t, b, a, d, e, l, k, h8, h7, h6, h5, r = ring.gens()
    q = x**4 + t * x**3
    base = x**10 - t * x**9
    # 54. The free a may be taken to be zero, here kept arbitrary.
    c = x**6 - 2 * t * x**5 + b * x**3
    m = b - 3 * t**3
    assert (q + m * x) * (x**2 - 3 * t * x) + 3 * t**2 * q + 3 * t * m * x**2 == c
    d0 = h8 + 2 * t**2 - a
    e0 = h7 - b + 2 * t * d0 - 2 * a * t
    h = (c + a * q + l * x**2 + k * x) * (q + d0 * x**2 + e0 * x)
    w6 = a * d0 + a * t**2 + b * t - 2 * t * e0 + l
    w4 = a * e0 * t + b * e0 + d0 * l + k * t
    r5 = a * d0 * t + a * e0 + b * d0 + k + l * t + 2 * t * w6
    r3 = d0 * k + e0 * l - b * w6 - t * w4
    assert (
        h - w6 * c - w4 * q - e0 * k * x**2
        == base + h8 * x**8 + h7 * x**7 + r5 * x**5 + r3 * x**3
    )
    assert 3 * t * (d0 - t**2) - (e0 - b - t * d0) == 2 * b + 2 * t * h8 + t**3 - h7
    # 48. The old octic is computed by the two shifted quartics.
    c8 = (q + a * x**2 + b * x) * (q + d * x**2 + e * x)
    assert c8 - b * e * x**2 - (a * d + t * (b + e)) * q == (
        x**8
        + 2 * t * x**7
        + (t**2 + a + d) * x**6
        + (t * (a + d) + b + e) * x**5
        + (a * e + b * d - t * (a * d + t * (b + e))) * x**3
    )
    a6 = h8 + 6 * t**2 - r
    a5 = h7 + 3 * t * a6 - 2 * t * r
    u = h6 + 3 * t * a5 - a6 * r
    a3 = h5 + 2 * t * u - a5 * r
    # Separate the X^3 correction after stripping X^4.
    c = x**8 + 2 * t * x**7 + a6 * x**6 + a5 * x**5 + a3 * x**3
    a4 = -3 * t * a3 - 3 * t * t * u
    v = t * a4 - r * a3
    h = (c + u * q + v * x) * (x**2 - 3 * t * x) + r * c - a4 * q + 3 * t * v * x**2
    assert h == base + h8 * x**8 + h7 * x**7 + h6 * x**6 + h5 * x**5
    assert (a3 - 7 * t * r**2).degrees()[-1] <= 1
    print("Two exact prefix reconstructions PASS")


X = fmpz_poly([0, 1])


def chart(z, eps, ups):
    def row(i, basis):
        return sum(z[i + k] * v for k, v in enumerate(basis))

    t = z[0]
    Q = X**4 + t * X**3
    L = X**3 + eps * (X**6 - 2 * t * X**5) + ups * X**5
    H = X**10 - t * X**9 + row(1, [X**8, X**7, X**6, X**5])
    U = [L, Q, X**2, X]
    T = (H + row(5, U)) * (Q + row(9, U[-2:]))
    V = [H, *U]
    M = T + row(11, V)
    R = H + row(16, U)
    N = row(20, V)
    K = row(25, V)
    P = M**2 - N**2 + z[30] * (R**2 - K**2)
    J = M * R - N * K
    W = [J, T, *V, X**0]
    F = P + row(31, W)
    G = P + row(39, W[:-1])
    return F * G + row(46, W)


def dr(z, k):
    w = z[:]
    w[k] += X**64
    f = chart(w, w[54], w[55])
    assert f[56] == 1 and not f[55] and not f[55 + 64] and not f[56 + 64]
    return [int(f[j + 64]) for j in range(5, 55)]


def determ(cols, ws):
    return int(fmpz_mat(cols + ws).det())


def check(raw):
    assert len(raw) == 49 and raw[30] > 0 and raw[0]
    z = [fmpz_poly([j]) for j in raw + [0] * 7]
    J = [dr(z, k) for k in range(49)]
    n, m = dr(z, 54), dr(z, 55)
    t = raw[0]
    e5 = [1] + [0] * 49
    # Order 56, 54, 48. Divide out the chart scaling at the 48 end.
    V = [e5, [-2 * t, 1] + [0] * 48, [5 * t, 1] + [0] * 48]
    W = [m, n, [x + 7 * t * y for x, y in zip(n, m)]]
    b = [determ(J, [v]) for v in V]
    a = [determ(J, [v]) for v in W]
    c = [determ(J[1:], [w, v]) for w, v in zip(W, V)]
    s = [determ(J[1:], [e5, v]) for v in V]
    assert all(b + c) and s[1] == s[2] != 0 and not s[0]
    r = [Fraction(v, u) for v, u in zip(s, b)]
    assert len(set(r)) == 3
    k = [Fraction(b[0] * v, u * u) for v, u in zip(c, b)]
    p = Fraction(a[0], b[0])
    K = (Fraction(a[1], b[1]) - p) / r[1]
    assert K and Fraction(a[2], b[2]) == p + K * r[2]
    assert ((k[1] - k[0]) / r[1] - (k[2] - k[0]) / r[2]) == K * (r[1] - r[2])
    linear = (k[1] - k[0]) / r[1] - K * r[1]
    disc = linear**2 - 4 * K * k[0]
    assert disc != 0
    print("discriminant sign", 1 if disc > 0 else -1)
    print("z", raw)
    for key, value in zip(("a", "b", "c", "s"), (a, b, c, s)):
        print(key, *value)
    print("K", K)
    print("sign(k) in order 56, 54, 48", *[1 if y > 0 else -1 for y in k])
    return K, k, r, (a, b, c, s)


if __name__ == "__main__":
    prefixes()
    win = [
        1,
        0,
        -1,
        2,
        2,
        0,
        2,
        -1,
        1,
        -1,
        -1,
        -2,
        1,
        -1,
        -1,
        2,
        2,
        2,
        -1,
        1,
        -1,
        -2,
        -2,
        1,
        -2,
        -1,
        1,
        -1,
        -1,
        -2,
        1,
        1,
        0,
        0,
        -2,
        -1,
        0,
        0,
        -2,
        -1,
        0,
        -1,
        0,
        1,
        -1,
        -1,
        1,
        2,
        0,
    ]
    lose = [
        1,
        -2,
        1,
        2,
        0,
        -2,
        -2,
        -2,
        -2,
        -2,
        0,
        0,
        -2,
        2,
        1,
        2,
        1,
        -2,
        1,
        2,
        -2,
        1,
        -1,
        -1,
        -2,
        2,
        -1,
        -1,
        0,
        -2,
        1,
        1,
        1,
        -2,
        0,
        2,
        -2,
        0,
        1,
        -1,
        -2,
        -1,
        1,
        0,
        -2,
        -2,
        -2,
        -1,
        -1,
    ]
    K, k, r, _ = check(win)
    assert k[1] * k[2] < 0
    K, k, r, _ = check(lose)
    assert all(K * y < 0 for y in k)
    separated = [
        1,
        1,
        -2,
        1,
        0,
        -1,
        0,
        1,
        0,
        -1,
        0,
        -1,
        2,
        2,
        0,
        -1,
        -2,
        -1,
        -2,
        -2,
        -2,
        1,
        2,
        -2,
        -2,
        -1,
        0,
        0,
        0,
        1,
        1,
        1,
        0,
        -1,
        -2,
        -1,
        1,
        0,
        1,
        -1,
        -1,
        0,
        2,
        -1,
        -1,
        2,
        2,
        1,
        -1,
    ]
    K, k, r, _ = check(separated)
    assert all(K * y > 0 for y in k)
    linear = (k[1] - k[0]) / r[1] - K * r[1]
    assert linear**2 > 4 * K * k[0]
    assert (2 * K * r[1] + linear) * (2 * K * r[2] + linear) < 0
    print("PASS")
