"""Check the 39-variable secant chart directly, without cubic Taylor jets."""

from flint import nmod_mat, nmod_mpoly_ctx, nmod_poly

p = 127


def inv(a):
    return pow(int(a), -1, p)


H0 = -inv(3) % p
T = nmod_poly([0, 1], p)
U = T**32
I = T**0
W = U**2
R = U**3


def get(P, i, j=0):
    return int(P[32 * j + i])


def layer(P, j=0):
    return nmod_poly([get(P, i, j) for i in range(12)], p)


def solve(A, Y):
    mat = nmod_mat(A, p)
    out = mat.solve(nmod_mat([[u] for u in Y], p))
    return [int(t) for t in out.entries()], int(mat.det())


def diff(fn, x, j):
    def value(d):
        z = list(x)
        z[j] = (z[j] + d) % p
        return fn(z)

    return [
        (a - 8 * b + 8 * c - d) * inv(12) % p
        for a, b, c, d in zip(*(value(s) for s in (-2, -1, 1, 2)), strict=True)
    ]


def jac(fn, x):
    return list(zip(*(diff(fn, x, i) for i in range(len(x))), strict=True))


def shape():
    # The specialization k=n=1 gives alpha=lambda=1.
    a = p - 2
    G = T**5 + a * T**4 + 2 * T**3 + T - 1
    F, D = divmod(T**11, G)
    assert D.degree() <= 3
    r, s = get(D, 3), get(D, 2)
    terms = [G * T**i for i in range(6)] + [F * T**i for i in range(4)] + [r * T]
    mat = [[get(f, i) for f in terms] for i in range(1, 11)]
    mat.append([0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -2])

    def system(rhs, last):
        v, d = solve(mat, [get(rhs, i) for i in range(1, 11)] + [last])
        assert d == 30
        return nmod_poly(v[:6], p), nmod_poly(v[6:10], p), v[10]

    G14 = 2 * inv(3) * T**4
    F1, G1, j = system(-F * G14 - r * H0 * T**2 - s * T, -2 * a * inv(3))
    G1 += G14
    F2, G2, m = system(-F1 * G1, inv(9))
    assert (-inv(3) - 2 * m) % p == 100
    # Include the coefficient equations for the two t^3 entries.
    cols = [T**i * G for i in range(5)] + [T**i * F for i in range(4)]
    cols += [F1 * G2 + G1 * F2, 2 * F1 * G1 + (7 * s - r * T) * inv(3), r * I]
    top = [[get(f, i) for f in cols] for i in range(10)]
    top.append([0] * 8 + [1, 0, -4 * inv(3), 0])
    top.append([0, 0, 0, 1, 0, 0, 0, 0, a, 2 * m * inv(3), 4 * j * inv(3), -2])
    assert int(nmod_mat(top, p).det()) == 42
    shared = [1, H0, j, 1, H0, (j + m) % p, 1 + 7 * inv(3), 1, a, r, s]
    return shared, F + F1 * U + (F1 + F2) * W, G + G1 * U + (G1 + G2) * W


def prefix(shared):
    k, h, j, n, i, v, g, ell, *_ = shared
    H = T**2 + k * T * U + n * T * W + g * R
    Q = (
        T**3
        + (h * T**2 + j * T) * U
        + (i * T**2 + v * T) * W
        + ((g + n * h + k * i - 2 * k * n) * T + ell) * R
    )
    return H, Q


def arm(shared, l, r):
    # A position has 13 coefficients interpolated as l + v*r.
    H, Q = prefix(shared)

    def parts(t, first):
        x, y, d, k1, e1, k2, e2, pt, ph, u, s, z, w = t
        N = first * H + y * T + k1 * U + k2 * W
        C = first * 2 * Q + d * T + e1 * U + e2 * W
        read = pt * Q + ph * H + u * T + s + z * U + w * W
        return x, N, C, read

    x, A, B, g = parts(l, 1)
    y, C, D, h = parts(r, 0)
    f0 = x * A**2 + inv(2) * A * B + g
    f1 = y * A**2 + 2 * x * A * C + inv(2) * (A * D + B * C) + inv(4) * B**2 + h
    f2 = x * C**2 + 2 * y * A * C + inv(2) * (C * D + B * D)
    f3 = y * C**2 + inv(4) * D**2
    return [f.truncate(128) for f in (f0, f1, f2, f3)]


def factors(vec):
    a = vec[8]
    s, t = vec[-2:]
    p0, p1, p2, p3 = arm(vec[:11], vec[11:24], vec[24:37])
    g = p0 - t * p2 - s * t * p3
    f = p1 + s * p2 + (s * s - t) * p3 - a * g
    return f, g


def output(vec):
    H, Q = prefix(vec[:11])
    f, g = factors(vec)
    return (f * g + vec[9] * Q + vec[10] * H).truncate(128)


def rows(vec):
    r = output(vec)
    return [get(r, i // 4, i % 4) for i in range(3, 43) if i != 4]


def low(P):
    return [get(P, i) for i in range(5)] + [
        get(P, i, j) for j in (1, 2) for i in range(4)
    ]


def point(S, Y):
    shared, _, G = S
    # Solve the thirteen mark equations directly. At v=0 the old readouts
    # first match the pure terms. The two low pairs have triangular pivots.
    x = (shared[8] - Y) % p

    def substitute(d):
        l = [x, Y, d] + [0] * 10

        def remainder():
            return G - arm(shared, l, [0] * 13)[0]

        for slot in (3, 2, 1, 0):
            l[10 - slot] = get(remainder(), slot)
        for j in (1, 2):
            l[1 + 2 * j] = get(remainder(), 3, j)
            l[2 + 2 * j] = 2 * get(remainder(), 2, j) % p
            l[10 + j] = get(remainder(), 0, j)
        r = remainder()
        return l, get(r, 1, 1), (get(r, 1, 2) - get(r, 1, 1)) % p

    b0 = substitute(0)[2]
    slope = (substitute(1)[2] - b0) % p
    assert slope == p - 100
    return substitute(-b0 * inv(slope) % p)


def contact(S, Y):
    shared, F, G = S
    a = shared[8]
    l, e1, e2 = point(S, Y)
    assert not e1 and not e2
    A = jac(lambda w: low(arm(shared, w, [0] * 13)[0]), l)
    q0, q1, _, _ = arm(shared, l, [0] * 13)
    assert all(not t for t in low(G - q0))
    r, det = solve(A, low(F + a * G - q1))
    vec = shared + l + r + [0, 0]
    FF, GG = factors(vec)
    assert all(
        layer(FF, k) == layer(F, k) and layer(GG, k) == layer(G, k) for k in range(3)
    )
    Yout = output(vec)
    assert (
        (layer(Yout) - T**11).degree() <= 1
        and layer(Yout, 1).degree() <= 0
        and layer(Yout, 2).degree() <= 0
    )
    assert get(Yout, 9, 3) == 4
    col = jac(rows, vec)
    full = int(nmod_mat(col, p).det())
    assert full
    inverse = nmod_mat(col, p).inv()
    indices = [i for i in range(3, 43) if i != 4]
    normal = [int(inverse[38, indices.index(4 * i + 3)]) for i in range(9)]
    values = [get(Yout, i, 3) for i in range(9)]
    assert all(values) and all(normal)
    return vec, det, full, values, normal


def part(F, h):
    return nmod_poly([int(F.to_dict().get((i, h), 0)) for i in range(10)], p)


def finite(S, vec):
    shared, F, G = S
    _, _, j, _, _, v, g, ell, a, *_ = shared
    m = (v - j) % p
    A, C = vec[11], vec[24]
    FF, GG = factors(vec)
    ctx = nmod_mpoly_ctx.get(("u", "Y"), p)
    u, d = ctx.gens()
    y = d + a - A
    D = u * u - 4 * (A * u + C)
    P = A * u + C

    def mark(j, k):
        return get(F, j, k) + (a + u) * get(G, j, k)

    B = mark(4, 0) - P
    J = (u * B - y * D) * inv(2)
    K = (B * B - y * y * D) * inv(4)
    phi3 = mark(3, 0) - J
    phi2 = mark(2, 0) - K
    c0 = mark(3, 1) - H0 * B - j * u - 2 * P
    c1 = mark(2, 1) - j * B - J - H0 * phi3
    c2 = mark(1, 1) - j * phi3 - phi2
    d0 = mark(3, 2) - mark(3, 1) - m * u - H0 * (2 * j + u)
    d1 = mark(2, 2) - mark(2, 1) - B * m - H0 * c0 - j * j - j * u - P
    d2 = mark(1, 2) - mark(1, 1) - j * c0 - c1 - m * phi3
    f = c2 - (B - y * u) * inv(2) * c0 - y * c1
    q = d2 - (B - y * u) * inv(2) * d0 - y * d1
    target = get(FF, 0, 3) + (a + u) * get(GG, 0, 3)
    residual = D * (phi3 * ell + phi2 * g - target - 2 * f * inv(33))
    residual += inv(2) * (
        D * c0 * (c0 + d0) - (u * c0 - 2 * c1) * (u * (c0 + d0) - 2 * (c1 + d1))
    )
    assert f.degrees()[1] <= 2 and q.degrees()[1] <= 1 and residual.degrees()[1] <= 1
    assert max(f.degrees()[0], q.degrees()[0], residual.degrees()[0]) < 10
    Q0, Q1 = part(q, 0), part(q, 1)
    first = part(f, 0) * Q1**2 - part(f, 1) * Q0 * Q1 + part(f, 2) * Q0**2
    second = part(residual, 0) * Q1 - part(residual, 1) * Q0
    assert first.degree() == second.degree() == 3
    resultant = int(first.resultant(second))
    assert resultant
    return list(map(int, first.coeffs())), list(map(int, second.coeffs())), resultant


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    S = shape()
    roots = [i for i in range(p) if not point(S, i)[1]]
    print("All roots, direct reciprocal product", roots)
    assert roots == [31, 51, 99]
    expected = {31: (5, 30, 14), 51: (116, 25, 10), 99: (12, 22, 44)}
    for y in roots:
        vec, piv, det, values, normal = contact(S, y)
        print("cubic values", values, "pi derivatives", normal)
        a, b, resultant = finite(S, vec)
        assert (piv, det, resultant) == expected[y]
        print(
            "root",
            y,
            "mark derivative",
            piv,
            "full 39 derivative",
            det,
            "finite cubics",
            a,
            b,
            "resultant",
            resultant,
        )
    print("PASS")
