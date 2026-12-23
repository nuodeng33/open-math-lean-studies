"""A real fold with regular representations continuing across it."""

from itertools import combinations

from flint import nmod_poly

import nil_secant44 as sec
from nil_five44 import F1, F2, G1, G2, F, G, Poly, Q, a, b, h, j, m
from nil_secant44 import (
    Dual,
    Jet,
    add,
    cubic,
    layers,
    mul,
    position,
    ratio,
    solve,
    tests_at,
    times,
)


def scaled(v, Y, z):
    M = -Q(1, 3) - 2 * m
    x = a - Y
    b0 = 2 * a * a - b
    D = 1 - 4 * v * x
    B = Y + b0 * v
    J = (b0 + 4 * x * Y - z * D) / 2
    K = (2 * b0 * Y + 4 * x * Y * Y - 2 * z * Y * D + v * (b0 * b0 - z * z * D)) / 4
    y = Y + v * z

    def mark(F, G, k):
        return G[k] + v * (F[k] + a * G[k])

    ph3 = mark(F, G, 3) - J
    ph2 = mark(F, G, 2) - K
    c0 = mark(F1, G1, 3) - h * B - j - 2 * x
    c1 = mark(F1, G1, 2) - j * B - J - h * ph3
    c2 = mark(F1, G1, 1) - j * ph3 - ph2
    d0 = mark(F2, G2, 3) - m - h * (2 * j * v + 1)
    d1 = mark(F2, G2, 2) - B * m - h * c0 - v * j * j - j - x
    d2 = mark(F2, G2, 1) - j * c0 - c1 - m * ph3
    f = c2 - (b0 - z) * c0 / 2 - y * c1
    q = d2 - (b0 - z) * d0 / 2 - y * d1
    return f + 2 * j / M * q, q


Y = Poly([0, 1])
P, Q0 = scaled(0, Y, 0)


M = -Q(1, 3) - 2 * m
z = -Q0 / M
dr = (scaled(1, Y, z)[0] - scaled(-1, Y, z)[0]) / 2
g, inv, _ = P.derivative().xgcd(P)
assert g == 1
C = dr * inv % P
A = a - Y


def finite(u):
    P0 = A * u + C
    B = 2 * a * a - b - P0 + a * u
    D = u * u - 4 * P0

    def mark(F, G, k):
        return F[k] + (a + u) * G[k]

    def raw(y):
        J = (u * B - y * D) / 2
        K = (B * B - y * y * D) / 4
        ph3 = mark(F, G, 3) - J
        ph2 = mark(F, G, 2) - K
        c0 = mark(F1, G1, 3) - h * B - j * u - 2 * P0
        c1 = mark(F1, G1, 2) - j * B - J - h * ph3
        c2 = mark(F1, G1, 1) - j * ph3 - ph2
        d0 = mark(F2, G2, 3) - u * m - h * (2 * j + u)
        d1 = mark(F2, G2, 2) - B * m - h * c0 - j * j - j * u - P0
        d2 = mark(F2, G2, 1) - j * c0 - c1 - m * ph3
        f = c2 - (B - y * u) * c0 / 2 - y * c1
        q = d2 - (B - y * u) * d0 / 2 - y * d1
        return f, q

    f0, q0 = raw(Y)
    f1, q1 = raw(Y + 1)
    f2 = -11 * D / 12
    f1 -= f0 + f2
    q1 -= q0
    return (f0 * q1 * q1 - f1 * q1 * q0 + f2 * q0 * q0) % P


def rational_signs():
    poly = [154132926, 58644168, 43209863, 68474599]
    assert P == -Q(11, 205423797) * Poly(poly)
    assert nmod_poly(poly, 7).degree() == 3 and not nmod_poly(poly, 7).roots()
    assert nmod_poly(poly, 101)(52) == 0 and nmod_poly(poly, 101).derivative()(52) != 0
    low, high = Q(-130164, 100000), Q(-130163, 100000)
    assert P(low) > 0 > P(high)

    def sign(q):
        lower = Q(0)
        upper = Q(0)
        for i, w in enumerate(q.coeffs()):
            x = w * low**i
            y = w * high**i
            lower += min(x, y)
            upper += max(x, y)
        assert lower > 0 or upper < 0
        return 1 if lower > 0 else -1

    assert sign(P.derivative()) == -1
    assert sign((A * A + C) % P) == -1
    signs = [sign(finite(t)) for t in (-5, -4, 0, 1, 2)]
    assert signs == [1, -1, -1, 1, -1]
    print("cubic root in", low, high, "finite signs", signs)


params = [-1, 1, 0, -1]


def lift(S, root):
    v = Jet(0, 1)
    f = cubic(S)
    der = f[1] + 2 * root * f[2] + 3 * root * root * f[3]
    Y = Dual(root) - position(S, Dual(0), Dual(root), Dual(0))[0] / der
    M = -ratio(1, 3) - 2 * S.m
    z = -position(S, Dual(0), Y, Dual(0))[1] / M
    der = f[1] + 2 * Y * f[2] + 3 * Y * Y * f[3]
    Y, z = Jet(Y), Jet(z)
    for n in range(1, 4):
        Y.v[n] = -position(S, v, Y, z)[0][n] / der
        z.v[n] = -position(S, v, Y, z)[1][n] / M
    assert all(c.empty() for r in position(S, v, Y, z) for c in r.v)
    values = position(S, v, Y, z, True)
    L = [[r[i] for r in values] for i in range(4)]
    A = S.G[4] - Y[0]
    C = -Y[1]
    return A, C, L


def roots(poly):
    return [
        i
        for i in range(sec.p)
        if sum(x.c * i**j for j, x in enumerate(poly)) % sec.p == 0
    ]


def at_infinity(S, root):
    A, C, L = lift(S, root)
    e = [tests_at(S, A, C, L[0][0], L[1][0], Dual(i)) for i in range(6)]
    H = [[i**j for j in range(6)] for i in range(6)]
    p, _ = solve(H, [r[0] for r in e])
    assert all(q.empty() for q in p[4:])
    return A, C, L, roots(p[:4])


def lower_point(S, A, C, u):
    v = Dual(u).inv()
    Y = S.G[4] - A - C * v
    q = position(S, v, Y, Dual(0))[1]
    qa = position(S, v, Y, Dual(1))[1] - q
    z = -q / qa
    assert (1 - 4 * v * (A + C * v)).c
    assert all(not val.c for val in position(S, v, Y, z))
    return v, Dual(Y.c), Dual(z.c)


def solve_energies(S, A, C, L, units):
    # Start at zero parameters and read the three independent linear columns.
    rows = []
    for u in units:
        v, Y, z = lower_point(S, A, C, u)
        cv = position(S, v, Y, z, True)[0] - L[0][0] - v * L[1][0]
        rows.append(cv)
    x, det = solve([r.grad[4:] for r in rows], [-r.c for r in rows])
    return [q.c for q in x], det.c


def base_values(S, G3, F3a):
    return add(
        mul(add(S.F, times(-S.G[4], S.G)), G3),
        mul(S.G, F3a),
        times(S.alpha, add(mul(S.F1, S.G2), mul(S.F2, S.G1))),
        times(2 * S.lam, mul(S.F1, S.G1)),
        [S.r * S.ell + S.s * (1 + 7 * S.lam / 3), S.r * (1 - S.lam / 3)],
    )


def jac(W, A, B):
    assert (W[9] - 4).empty() and W[10].empty()
    matrix = [[*(w.grad), A[i].c, B[i].c] for i, w in enumerate(W[:9])]
    _, K = solve(matrix, [0] * 9)
    return K.c, matrix


def at_finite(S, A, C, L, u):
    v, Y, z = lower_point(S, A, C, u)
    v = Dual(v.c)

    # First partials in v, Y and z with the seven shape and cubic variables fixed.
    def direction(a, b, c):
        return [q[1] for q in position(S, Jet(v, a), Jet(Y, b), Jet(z, c))]

    fv = direction(1, 0, 0)
    fY = direction(0, 1, 0)
    fz = direction(0, 0, 1)
    M = [[y, z] for y, z in zip(fY, fz, strict=True)]
    dY, det = solve(M, [-q for q in position(S, v, Y, z)])
    dv, _ = solve(M, [-q for q in fv])
    Y = Jet(Y + dY[0], dv[0])
    z = Jet(z + dY[1], dv[1])
    W = position(S, Jet(v, 1), Y, z, True)
    assert all((r[0] - f - v * g).c == 0 for r, f, g in zip(W, L[0], L[1], strict=True))
    assert all(r[0].empty() and not r[1].c for r in position(S, Jet(v, 1), Y, z))
    return v, [q[0] for q in W], [q[1] for q in W], det.c


def choose_pair(S, a, b):
    v0, W0, P0, _ = a
    v1, W1, P1, _ = b
    slope = times((v0 - v1).inv(), add(W0, times(-1, W1)))
    value = add(W0, times(-v0, slope))
    W = base_values(S, value, slope)
    H = add(S.F, times(-S.G[4], S.G))

    def motion(r, t, P):
        delta = times((r - t).inv(), add(P, times(-1, slope)))
        return mul(add(S.G, times(-t, H)), delta)

    return W, jac(W, motion(v0, v1, P0), motion(v1, v0, P1))


def mixed(S, L, w):
    v, Wf, Df, _ = w
    assert all((x - a - v * b).c == 0 for x, a, b in zip(Wf, L[0], L[1], strict=True))
    slope = times(v.inv(), add(Wf, times(-1, L[0])))
    image = base_values(S, L[0], slope)
    H = add(S.F, times(-S.G[4], S.G))
    normal = mul(add(H, times(-v.inv(), S.G)), L[2])
    tangent = mul(S.G, times(v.inv(), add(Df, times(-1, slope))))
    return jac(image, normal, tangent)


def unit_normal(A, i):
    n, _ = solve(list(zip(*A, strict=True)), [int(i == j) for j in range(9)])
    return [q.c for q in n]


def replay():
    if not __debug__:
        raise RuntimeError("enable assertions")
    rational_signs()
    sec.p = 101
    S = layers(params + [0, 0, 0])
    root = 52
    A, C, L, units = at_infinity(S, root)
    assert units == [15, 75, 97]
    print("prime", sec.p, "infinite branch", root, "finite roots", units)
    sol, K = solve_energies(S, A, C, L, units)
    assert sol == [10, 10, 52] and K == 93
    print("solution", sol, "determinant", K)
    S = layers(params + sol)
    assert sec.upper_test(S) == 38 and (1 + 77 * S.lam / 9).c == 8
    A, C, L = lift(S, root)
    W = base_values(S, L[0], L[1])
    H = add(S.F, times(-S.G[4], S.G))
    sig = mul(S.G, L[2])
    pi = times(-1, add(mul(H, L[2]), mul(S.G, L[3])))
    d, M = jac(W, sig, pi)
    assert d == 85
    print("symmetric determinant", d)
    normals = [unit_normal(M, 8)]
    candidates = [at_finite(S, A, C, L, u) for u in units]
    pivots = [q[3] for q in candidates]
    assert pivots == [90, 90, 26]
    print("finite lower determinants", pivots)
    dets = []
    for i, other in combinations(range(3), 2):
        WT, (d, M) = choose_pair(S, candidates[i], candidates[other])
        assert all(x.c == y.c for x, y in zip(WT, W, strict=True))
        dets.append(d)
    assert dets == [59, 84, 62]
    print("finite pair determinants", dets)
    dets = []
    for cand in candidates:
        d, M = mixed(S, L, cand)
        dets.append(d)
        normals.append(unit_normal(M, 7))
    assert dets == [27, 87, 9]
    print("mixed determinants", dets)
    _, minor = solve([row[:4] for row in normals], [0] * 4)
    assert minor.c == 20
    print("normal minor", minor.c)
    print("PASS")


if __name__ == "__main__":
    replay()
