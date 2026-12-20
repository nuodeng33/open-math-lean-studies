"""Exact arithmetic for C-RESIDUE.md. Requires python-flint 0.9.0."""

import itertools

from flint import fmpq as Q
from flint import fmpq_mat, fmpq_mpoly_ctx, fmpq_poly

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def coeff(P, Q, n):
    return sum(
        (a * Q[n - i] for i, a in P.items() if n - i in Q), next(iter(P.values())) * 0
    )


def prod(*ps):
    z = ps[0]
    for p in ps[1:]:
        z = {j: coeff(z, p, j) for j in range(min(z) + min(p), max(z) + max(p) + 1)}
    return z


def add(*ps):
    return {
        n: sum(p.get(n, 0) for p in ps) for n in set().union(*(p.keys() for p in ps))
    }


def scale(z, p):
    return {j: z * i for j, i in p.items()}


def divide(P, X, low=0):
    """Divide by monic X, computing coefficients down to low."""
    x = P.copy()
    q = {}
    for j in reversed(range(low, max(P) - max(X) + 1)):
        f = x.get(j + max(X), next(iter(X.values())) * 0)
        q[j] = f
        for c, z in X.items():
            x[j + c] = x.get(j + c, 0) - f * z
    return q, x


def root(P, low):
    n = max(P) // 2
    q = {n: P[2 * n]}
    assert q[n] == 1
    for j in reversed(range(low, n)):
        q[j] = (P.get(j + n, 0) - coeff(q, q, j + n)) * Q(1, 2)
    return q


def leading(p, w, degree):
    out = {}
    for mon, cf in p.to_dict().items():
        wt = sum(i * j for i, j in zip(mon, w))
        assert wt <= degree
        if wt == degree:
            out[mon] = cf
    return p.context().from_dict(out)


def symbolic():
    names = ["r", "s", "d", "c", "A", "B", "k", "l", "h", "a", "K", "H4", "H2", "H1"]
    low = [*range(23), 24]
    ring = fmpq_mpoly_ctx.get(names + ["m"] + ["delta" + str(j) for j in low], "lex")
    r, s, d, c, A, B, k, l, h, a, K, H4, H2, H1, m, *y = ring.gens()
    one = ring.constant(1)
    u, v = 2 * k - A, 2 * l - B
    L = {4: one, 2: k, 1: l}
    Z = {4: one, 2: A - k, 1: B - l}
    H = {8: one, 6: A, 5: B, 4: H4, 3: h + A * l + B * k - 2 * k * l, 2: H2, 1: H1}
    D = add(H, scale(d, Z), {2: r, 1: s, 0: c})
    sigma = u * s + v * r - h * d
    delta = dict(zip(low, y))
    Y = add(prod(H, H, H, add(L, {0: a}), add(L, {0: a})), delta)
    hk0 = -divide(delta, prod(H, H, L), -1)[0][-1]
    YD, I = divide(Y, D)
    T = root(add(YD, scale(K, prod(D, D))), -5)
    G = coeff(T, L, -1)
    assert T[-1] == Q(3, 8) * (2 * r * s - h * d * d) - Q(1, 2) * (hk0 - K * h)
    assert G.derivative(3) == Q(3, 4) * sigma
    M = {j: T[j] for j in range(13)}
    W = divide(M, D)[1]
    assert W[7] == 0
    assert [W[j] for j in (6, 5, 3)] == [
        Q(-3, 2) * z for z in (r, s, l * r + k * s - h * d)
    ]
    assert divide(M, D)[0][3] == 0
    shifted = add(M, {0: m})
    qn = add(scale(K, D), scale(m, L), {2: -T[-2], 1: -T[-3]})
    ku = add(scale(K, YD), scale(-K, prod(shifted, shifted)), prod(qn, qn))
    assert all(not ku[i] for i in range(12, 25))
    assert ku[11] == 2 * K * T[-1] and not ku[10]
    assert ku[9] == 2 * K * M[10] * T[-1]
    assert ku[7] == 2 * K * (G + M[8] * T[-1])

    # Logarithmic coefficients, using D log(D)' = D'.
    dd = {8 - j: z for j, z in D.items() if j < 8}
    psi = {}
    for j in range(1, 34):
        psi[j] = dd.get(j, 0) - sum(
            Q(i, j) * psi[i] * dd[j - i] for i in range(1, j) if j - i in dd
        )
    phi = sum(psi[j + 1] * yy for j, yy in Y.items())
    assert phi.derivative(3) == I[7]
    assert phi.derivative(3).derivative(3).derivative(3) == -6 * sigma
    for idx, exp in enumerate([2, 1, 4, 0]):
        deltaD = {j: z.derivative(idx) for j, z in D.items()}
        assert deltaD[exp] == 1
        assert phi.derivative(idx) == divide(prod(I, deltaD), D, -1)[0][-1]
        assert divide(prod(M, deltaD), D, -1)[0][-1] == -2 * T[-1].derivative(idx)
    a0 = 2 * A * B - 3 * A * l - 3 * B * k + 4 * k * l - h
    ca = H4 - (A - k) ** 2 - 2 * a
    leading7 = (
        r * s * (6 * d**5 - 20 * d**3 * c + 12 * d * c**2)
        + (r * v + s * u) * (-2 * d**6 + 5 * d**4 * c - c**3)
        + (6 * u * v - 4 * h) * d**7 * Q(1, 7)
        + (3 * h - 2 * u * v) * d**5 * c
        - 4 * h * d**3 * c**2
        + h * d * c**3
    )
    assert leading(phi, (1, 1, 1, 2), 7) == leading7
    assert leading(phi, (3, 1, 2, 4), 15) == r * (
        v * (-2 * d**6 + 5 * d**4 * c - c**3)
        + Q(10, 3) * l * r**2 * d**3
        - 4 * (B - l) * r**2 * d * c
        - Q(2, 5) * (B - l) * r**4
    )
    assert leading(phi, (1, 3, 2, 4), 15) == s * (
        u * (-2 * d**6 + 5 * d**4 * c - c**3)
        - Q(10, 3) * s**2 * d**3
        + 4 * s**2 * d * c
    )
    assert leading(phi, (-1, 1, 0, 1), 4) == s * (
        -u * c**3
        - Q(3, 2) * v * c**2 * s
        + (4 * d + ca) * c * s**2
        - a0 * s**3 * Q(1, 4)
    )
    print("C Laurent identities and four weight bounds OK")


def count(poly, left, right):
    """Sturm count, with None representing the infinite endpoints."""
    seq = [poly, poly.derivative()]
    while seq[-1].degree() > 0:
        p = -(seq[-2] % seq[-1])
        assert p
        seq.append(p)

    def changes(x, sgn):
        signs = []
        for f in seq:
            v = f(x) if x is not None else f.leading_coefficient() * sgn ** f.degree()
            if v:
                signs.append(1 if v > 0 else -1)
        return sum(i != j for i, j in itertools.pairwise(signs))

    for x in (left, right):
        if x is not None:
            assert poly(x) != 0
    return changes(left, -1) - changes(right, 1)


def discriminants():
    t = fmpq_poly([0, 1])
    b = Q(5, 8)
    a = b - t
    p, q, r = 2 * b, 5 * t - 7 * b - 2, (17 * b + 6) / 7 - 2 * t
    disc = (
        p * p * q * q
        - 4 * a * q**3
        - 4 * p**3 * r
        - 27 * a * a * r * r
        + 18 * a * p * q * r
    )
    assert disc.degree() == 4
    assert count(disc, None, None) == count(disc, 0, Q(11, 10)) == 2
    assert Q(11, 10) ** 2 < 2 * b

    g = Q(-5, 8)
    cr = -2 * t * t + Q(10, 3) * (g + 1) * t - Q(2, 5) * g
    dr = 4 * t * (5 * t - 4 * g) ** 3 - 27 * cr * cr
    assert count(dr, None, None) == 2
    for x, y, sgn in [(-2, -1, -1), (0, Q(1, 20), 1)]:
        assert count(dr, x, y) == 1 and count(cr, x, y) == 0
        assert cr(x) * sgn > 0

    cs = -2 * t * t - Q(10, 3) * t
    ds = 4 * t * (5 * t + 4) ** 3 - 27 * cs * cs
    assert ds == 4 * t * (98 * t**3 + 210 * t * t + 165 * t + 64)
    assert count(ds, None, None) == 2
    x, y = Q(-3, 2), -1
    assert count(ds, x, y) == 1 and count(cs, x, y) == 0 and cs(y) > 0
    print("C discriminants and signs OK")


def radius_change(pol, center, radius):
    """Absolute bound on |pol(center+h) - pol(center)| for ||h||_inf <= radius."""
    bound = Q(0)
    for ex, cf in pol.to_dict().items():
        outer = inner = abs(cf)
        for a, i in zip(center, ex):
            if i:
                inner *= abs(a) ** i
                outer *= (abs(a) + radius) ** i
        bound += outer - inner
    return bound


def contraction(eq, guess, w6):
    x = [Q(z, 10**20) for z in guess]
    radius = Q(1, 10**11)
    n = len(eq)
    jac = [[p.derivative(j) for j in range(n)] for p in eq]
    J = fmpq_mat([[p(*x) for p in row] for row in jac])
    inv = J.inv()

    def estimate(mat):
        return max(sum(abs(t) for t in row) for row in mat.tolist())

    rem = inv * fmpq_mat([[p(*x)] for p in eq])
    rad = estimate(rem)
    err = fmpq_mat([[radius_change(p, x, radius) for p in row] for row in jac])
    bound = estimate(fmpq_mat([[abs(t) for t in row] for row in inv.tolist()]) * err)
    print("radius fractions", float(rad / radius), float(bound))
    assert rad < radius / 100
    assert bound < Q(1, 4)
    assert -w6(*x) > radius_change(w6, x, radius)
    assert 0 < x[5] - radius < x[5] + radius < Q(1297, 960)
    return x[5] - radius, x[5] + radius


def check_last_three(D, L, K, M, T, YD, seeds):
    S = {2: -T[-2], 1: -T[-3]}
    base = add(YD, scale(-1, prod(M, M)), scale(K, prod(D, D)), scale(2, prod(D, S)))

    def project(pol):
        return [pol[j] - D[j] * pol[8] for j in (6, 5, 3)]

    p = project(prod(L, L))
    q = project(scale(2, add(prod(L, S), scale(-K, M), scale(K, prod(D, L)))))
    r = project(add(prod(S, S), scale(K, base)))
    assert p == [-4, 8, -4]
    disc = [b * b - 4 * a * c for a, b, c in zip(p, q, r)]
    det = sum(
        p[i] * (q[(i + 1) % 3] * r[(i + 2) % 3] - q[(i + 2) % 3] * r[(i + 1) % 3])
        for i in range(3)
    )
    boxes = [
        [(-1623, -1622), (-4534, -4533), (24669, 24670), (-183608, -183607)],
        [(2178, 2179), (10473, 10474), (-1764, -1763), (38271, 38272)],
    ]
    for seed, bounds in zip(seeds, boxes, strict=True):
        x = [Q(z, 10**20) for z in seed]
        for po, (low, high) in zip([*disc, det], bounds, strict=True):
            err = radius_change(po, x, Q(1, 10**11))
            assert low < po(*x) - err <= po(*x) + err < high
    print("Last three discriminants and determinants on both boxes OK")


def simultaneous():
    ring = fmpq_mpoly_ctx.get(["d4", "d2", "d1", "c", "beta", "K"], "lex")
    d4, d2, d1, c, beta, K = ring.gens()
    one = ring.constant(1)
    A, B, k, l = 1, -2, Q(-3, 2), 3
    u, v = 2 * k - A, 2 * l - B
    h = Q(5, 8) * u * v
    assert (u, v, h) == (-4, 8, -20)
    L = {4: one, 2: k * one, 1: l * one}
    D = {
        8: one,
        6: A * one,
        5: B * one,
        4: d4,
        3: (h + A * l + B * k - 2 * k * l) * one,
        2: d2,
        1: d1,
        0: c,
    }
    Y = {32: one}
    YD, I = divide(Y, D)
    T = root(add(YD, scale(K, prod(D, D))), -5)
    M = {j: T[j] for j in range(13)}
    W = divide(M, D)[1]
    at_H = {0: Q(-1, 3), 1: Q(65, 24), 2: Q(-25, 12), 3: 0}
    HH = {i: z.subs(at_H) for i, z in D.items()}
    la = add(L, {0: Q(19, 8) * one})
    delta = add(Y, scale(-1, prod(HH, HH, HH, la, la)))
    assert not any(delta[i] for i in [23, *range(25, 33)])
    assert all(W[j].subs(at_H) == 0 for j in (6, 5, 3))
    assert T[-1].subs(at_H) == h * (K - Q(1297, 960)) * Q(1, 2)
    eq = [T[-1], coeff(T, L, -1), I[7]] + [I[j] - beta * W[j] for j in (6, 5, 3)]
    seeds = [
        [
            -64002106309924450049,
            288977059041501862656,
            -181478559626788258664,
            513801658486374686253,
            -108605125972622578086399,
            133163609114357820529,
        ],
        [
            -26062477045639571585,
            313176669740930565701,
            -270819419044030211819,
            1233111117069143795413,
            204631216590040972629659,
            135027027078539391513,
        ],
    ]
    a, b = [contraction(eq, z, W[6]) for z in seeds]
    assert a[1] < b[0]
    print("Two disjoint negative-sheet solutions with G=0 OK")
    check_last_three(D, L, K, M, T, YD, seeds)


if __name__ == "__main__":
    symbolic()
    discriminants()
    simultaneous()
