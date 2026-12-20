"""H-JUMP.md. Contact jets, same-plane recovery and the two R14 ends."""

from itertools import permutations

from flint import nmod_mat as Matrix
from flint import nmod_poly as Poly

if not __debug__:
    raise RuntimeError("Use Python with assertions")

P = 1009
m = 5


def mat(rows):
    return Matrix(rows, P)


def jet(k):
    return Poly([k], P)


def poly(a):
    return Poly(a, P)


def prod(*x):
    a = x[0]
    for b in x[1:]:
        a = (a * b).truncate(m)
    return a


def inv(x):
    assert x[0]
    return x.inverse_series_trunc(m)


def det4(K):
    out = jet(0)
    for p in permutations(range(4)):
        odd = sum(p[i] > p[j] for i in range(4) for j in range(i + 1, 4)) % 2
        out += (-1 if odd else 1) * prod(*(K[i][p[i]] for i in range(4)))
    return out


def get_form(src):
    M = src[:15] + [jet(0), jet(1)]
    q, d, f, j = src[15:19]
    a, b = M[14] - d, M[13] - f
    g = M[11] - prod(a, f) - prod(b, d)
    n = src[19:26] + [g, j, f, d, jet(0), jet(1)]
    rho = src[26]
    sig = M[12] - j - prod(a, d)

    def G(i):
        return M[i] - n[i - 4] - prod(a, n[i - 2]) - prod(b, n[i - 1]) - prod(sig, n[i])

    u, v, r = (G(i) for i in [10, 9, 7])
    k = r - prod(d - a, v) - prod(f - b, u)
    delta = prod(2 * u, v, inv(k))
    A = d - a + prod(u, inv(delta))
    B = f - b + prod(v, inv(delta))
    chi = g - prod(A, f) - prod(B, d) + prod(2 * A, B)
    D = {8: jet(1), 6: A, 5: B, 3: chi}
    return M, n, q, rho, D, delta


def square(M, i):
    return sum(
        (
            prod(M[k], M[i - k])
            for k in range(max(0, i + 1 - len(M)), min(i + 1, len(M)))
        ),
        jet(0),
    )


E = [0, 1, 2, 4]
I = [3] + list(range(5, 31))
L = [8, 6, 5, 3]


def chart(src):
    M, n, q, rho, D, _ = get_form(src)
    # First 13 reversed coefficients of M/n, followed by the first nine moments.
    c = []
    for k in range(14):
        c.append(
            M[16 - k]
            - sum((prod(c[k - i], n[12 - i]) for i in range(1, min(12, k) + 1)), jet(0))
        )
    h = det4([[c[i + j + 5] for j in E] for i in E])
    y = [
        square(M, i) - prod(q, q, square(n, i)) + prod(rho, D.get(i, jet(0))) for i in I
    ]
    return y, h


def basis(d, i):
    return [int(j == i) for j in range(d)]


def sqrt_coordinates(out):
    X = poly([0, 1])
    y = X**32 + sum((X**i * t[0] for i, t in zip(I, out)), jet(0))
    S = X**16
    for i in reversed(range(15)):
        S += X**i * ((y - S**2)[16 + i] / 2)
    return y, S, y - S**2


def contact(initial, zero14):
    init = [jet(t) for t in initial]
    if zero14:

        def value():
            return sqrt_coordinates(chart(init)[0])[2][14]

        z = value()
        init[21] += 1
        slope = value() - z
        assert slope == -2 * init[15][0] ** 2 and slope
        init[21] -= 1 + z / slope
        assert not value() and init[21][0] == 358
    # Solve the remaining equation det K_E=0 by M_3.
    h = chart(init)[1][0]
    init[3] += 1
    diff = chart(init)[1][0] - h
    assert diff
    init[3] -= 1 + h / diff
    Y, H = chart(init)
    assert not H
    M, n, q, rho, D, delta = get_form(init)
    d, f = n[10], n[9]
    a, b = M[14] - d, M[13] - f
    x, y, z = M[14], M[13], M[11]
    assert q and delta and b
    A, B, chi = D[6], D[5], D[3]
    QD = 2 * chi + y * A + x * B - (2 * z - x * y) - 3 * A * B
    assert QD == (A - d + a) * (B - f + b) and QD

    def guard(i, j):
        return chi - A * j - B * i + 2 * i * j

    assert guard(a, b) and guard(d - A, f - B)
    _, S, R = sqrt_coordinates(Y)
    assert R[15] and bool(R[14]) != zero14
    print("M3, rho, D, delta", init[3], rho, [D[i] for i in L], delta)
    columns = []
    for i in range(27):
        src = init.copy()
        src[i] += poly([0, 1])
        y, h = chart(src)
        columns.append([int(t[1]) for t in y] + [int(h[1])])
    J = mat([c[:-1] for c in columns]).transpose()
    print("derivative determinant", J.det())
    U = J.inv()
    normal = mat([[c[-1] for c in columns]]) * U
    low = [normal[0, I.index(i)] for i in L]
    assert low[3]
    ds = sum(normal[0, j] * S[i] * 2 for j, i in enumerate(I))
    assert ds
    print("normal (R8,R6,R5,R3), S0 normal", low, ds)

    # Low ordinary directions are unchanged by the formal-square-root coordinates.
    def tangent(j):
        return [int(a) for a in basis(4, j)[:3]] + [int(-low[j] / low[3])]

    def eval_direction(w):
        val = [w[L.index(i)] if i in L else 0 for i in I]
        src = init.copy()
        for i in range(1, m):
            y, _ = chart(src)
            vec = mat([[(a if i == 1 else 0) - int(t[i])] for a, t in zip(val, y)])
            z = U * vec
            for b in range(27):
                src[b] += poly([0] * i + [int(z[b, 0])])
        y, h = chart(src)
        assert all(t == t0 + poly([0, k]) for t, t0, k in zip(y, Y, val))
        assert h[1] == 0
        return h

    D0 = [int(D[i][0]) for i in L]
    v1, v2 = tangent(1), tangent(2)
    assert not eval_direction(D0)

    def add(a, b, r):
        return [int((x + int(r) * y) % P) for x, y in zip(a, b)]

    def point(t):
        return add(v1, v2, t)

    def interpolate(vals):
        n = len(vals)
        A = mat([[pow(i, j, P) for j in range(n)] for i in range(n)])
        v = A.inv() * mat([[int(a)] for a in vals])
        return poly([int(v[j, 0]) for j in range(n)])

    q2 = interpolate([eval_direction(point(i))[2] for i in range(3)])
    b = interpolate([eval_direction(add(point(i), D0, 1))[2] - q2(i) for i in range(2)])
    assert b[1] and q2.gcd(b).degree() == 0
    assert eval_direction(v2)[2] == q2[2]
    print("second polar on (z,u,v) is z b(u,v)+q(u,v): ", b, q2)

    # Conic parameter w=-q D+b(v1+t v2). D occurs once, where b=0.
    def conic(t):
        return [int(-q2(t) * d + b(t) * a) for d, a in zip(D0, point(t))]

    jets = [eval_direction(conic(i)) for i in range(9)]
    assert all(not j[2] for j in jets)
    cubic = interpolate([j[3] for j in jets[:7]])
    quartic = interpolate([j[4] for j in jets])
    print("third, fourth", cubic, quartic)
    assert (cubic.degree(), quartic.degree()) == (6, 8)
    assert cubic.gcd(quartic).degree() == 1 and cubic.gcd(quartic).gcd(b).degree() == 1
    assert (cubic // b).gcd(quartic // b).degree() == 0
    return init, Y


sample = [(3 * i * i + 17 * i + 3) % 43 - 20 for i in range(27)]


def recover(init, Y):
    _, n0, q, _, D0, delta = get_form(init)
    n = poly([int(i[0]) for i in n0])
    D = poly([int(D0.get(i, jet(0))[0]) for i in range(9)])
    q, delta = q[0], delta[0]
    K = q * q
    X = poly([0, 1])
    y, S, _ = sqrt_coordinates(Y)
    d, f, g = n[10], n[9], n[7]
    A, B = D[6], D[5]
    a, b = S[14] - d, S[13] - f

    def candidate(j, t, c4=0):
        sig = S[12] - a * d - j
        p = X**12 + d * X**10 + f * X**9 + j * X**8 + g * X**7
        e = X**4 + a * X**2 + b * X + sig
        alpha, beta = A - d + a, B - f + b
        for i, w in zip([6, 5, 3], [alpha, beta, A * beta + B * alpha]):
            p += X**i * ((S - p * e)[i + 4] - t * w)
        p += X**4 * c4
        U = S + (p * p // S) * (K / 2) - (K * K / 8)
        for i in [2, 1, 0]:
            p -= X**i * ((y - U * U + K * p * p)[12 + i] / (2 * K))
        return y - U * U + K * p * p, p

    j0 = n[8]
    test, full = candidate(j0, delta, n[4])
    assert full == n and all(test[i] == 0 for i in range(9, 32))
    pivot = candidate(j0, delta + 1)[0][15]
    slope = candidate(j0 + 1, delta)[0][15]
    assert pivot

    def es(t, c4):
        r, _ = candidate(j0 + t, delta - t * slope / pivot, c4)
        assert all(r[i] == 0 for i in range(12, 32))
        return [r[i] for i in [11, 10, 9, 7]]

    l = es(1, 0)[0]
    r = es(-1, 0)[0]
    assert l + r and l - r
    t1 = (r - l) / (l + r)
    a0 = es(t1, 0)
    a1 = es(t1, 1)
    assert not a0[0] and not a1[0]
    assert a0[1] * a1[2] != a0[2] * a1[1]
    assert es(0, 0)[1] != es(0, 1)[1]
    print(
        "tau pivot and slope, E11 linear and quadratic, other root and incompatible E10,E9",
        pivot,
        slope,
        (l - r) / 2,
        (l + r) / 2,
        t1,
        a0[1] * a1[2] - a0[2] * a1[1],
    )


def fourteenth():
    from fourteen import (
        A,
        B,
        D,
        G,
        K,
        L,
        S,
        U,
        W,
        a,
        b,
        c,
        change,
        divide,
        one,
        pole,
        product,
        r,
        r3,
        t,
        u,
        v,
        zero,
    )
    from fourteen import jet as lead
    from fourteen_jump import det

    # The polynomial parts of N/q and M in FOURTEEN, before absorbing a constant.
    e = [zero, b, a, zero, one]
    e2 = product(e, e)
    Z, rem = divide(S, e2)
    T = divide(S, product(e2, e))[1][-1]
    D0 = divide(S, e)[0]
    for i in (0, 1, 2, 4):
        Z[i] = D0[i] = zero
    p = S[14] - 4 * a
    q = S[13] - 4 * b
    ell = T * L - rem[-1] / 2 - r / 2
    h = ell + b * U + a * W
    F = D0[:]
    for i, z0 in enumerate(Z):
        F[i] -= L * z0
    F[6] += U
    F[5] += W
    F[3] += h
    top, left = divide(product(F, F), S)
    P = F[:]
    P[4] += G
    P[2] += a * G + K * p / 8 - (left[14] + B[14]) / 2
    P[1] += b * G + K * q / 8 - (left[13] + B[13]) / 2
    m = [z / 2 for z in top]
    m[0] += G - K / 8

    M = [val + (K * m[i] if i < len(m) else zero) for i, val in enumerate(S)]
    shifts = {
        0: t**17 * c,
        1: t**3 * U,
        2: t * W,
        3: t * u,
        4: t * v,
        5: one,
        6: t * t * A,
        34: 4 + t**3 * r3,
    }
    for i in range(15):
        shifts[7 + i] = t ** (16 - i) * S[i]
    for i in range(3, 15):
        shifts[19 + i] = t ** (15 - i) * shifts[34] * (B[i] if i != 14 else t**3 * D)
    center = {
        2: -v / 2,
        1: 5 * v * v * (2 * u - v) / 12,
        21: 40 * u * u + 116 * u * v - 57 * v * v,
        32: 39 * u * u + 685 * u * v / 6 - 667 * v * v / 12,
        38: 10 * u * u + 73 * u * v / 3 - 149 * v * v / 12,
    }
    center[41] = change(
        -3 * S[13]
        - 6 * S[14] * u
        + 17 * S[14] * v
        - 12 * B[13] * v
        + 28 * u * u * v
        - 6 * u * v * v
        + 24 * u * A
        - 24 * v * A,
        center,
    )
    coeff = []
    for i in range(14):
        coeff.append(
            M[16 - i]
            - sum((coeff[i - j] * P[12 - j] for j in range(1, min(12, i) + 1)), zero)
        )
    moments = [change(pole(z, 1), shifts) for z in coeff[5:]]
    assert not moments[0]
    for size, order, expected in (
        (3, 6, v**5 * (20 * u - 13 * v) / 24),
        (4, 8, -(v**6) * (344 * u * u - 456 * u * v + 151 * v * v) / 24),
    ):
        idx = E[:size]
        form = det([[moments[i + j] for j in idx] for i in idx])
        assert min(k[35] for k in form.monoms()) == order
        result = change(lead(form, order), center)
        assert result == expected
        print("Scaled moment minor", size, "order", order, "coefficient", result)


if __name__ == "__main__":
    for on_wall in (False, True):
        print("Prime", P, "R14=0 imposed", on_wall)
        source, values = contact(sample, on_wall)
        recover(source, values)
    fourteenth()
