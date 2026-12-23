"""The five simple positions and the fourfold incidence in 39 coordinates."""

from itertools import combinations

from flint import nmod_mat, nmod_poly

import nil_secant44_direct as d

targets = [i for i in range(3, 43) if i != 4]
wcols = [targets.index(4 * i + 3) for i in range(9)]


def init(p):
    d.p = p
    d.H0 = -d.inv(3) % p
    d.T = nmod_poly([0, 1], p)
    d.U = d.T**32
    d.W = d.U**2
    d.R = d.U**3
    d.I = d.T**0


def base(k, n, ell):
    p = d.p
    t = d.T
    a = -1
    G = t**5 - t**4 + t**3 - t - 1
    F, R = divmod(t**11, G)
    assert F == t**6 + t**5 - t**3 + 3 * t + 4
    r, s = d.get(R, 3), d.get(R, 2)
    cols = [G * t**i for i in range(6)] + [F * t**i for i in range(4)] + [r * t]
    A = [[d.get(f, i) for f in cols] for i in range(1, 11)] + [
        [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -2]
    ]

    def solve(rhs, last):
        z, det = d.solve(A, [d.get(rhs, j) for j in range(1, 11)] + [last])
        assert det
        return nmod_poly(z[:6], p), nmod_poly(z[6:10], p), z[10]

    lead = 2 * d.inv(3) * t**4
    F1, G1, j = solve(-F * lead - r * d.H0 * t**2 - s * t, -2 * a * d.inv(3))
    G1 += lead
    F2, G2, m = solve(-F1 * G1, d.inv(9))
    assert (516 * j + 671) % p == 0 and (183184128 * m + 783751277) % p == 0
    shared = [
        i % p
        for i in (
            k,
            k * d.H0,
            k * j,
            n,
            n * d.H0,
            n * j + k * k * m,
            1 + 7 * k * n * d.inv(3),
            ell,
            a,
            r,
            s,
        )
    ]

    def app(f, x, y):
        return f + k * x * d.U + (n * x + k * k * y) * d.W

    return shared, app(F, F1, F2), app(G, G1, G2)


def mark(S, v, x):
    s, F, G = S
    k, n = s[0], s[3]
    p = d.p
    target = G + v * (F + s[8] * G)
    disc = (1 - 4 * v * x) % p
    assert disc

    def trial(c):
        l = [x, (s[8] + v - x - v * c) % p, c] + [0] * 10

        def remainder():
            z = d.arm(s, l, [0] * 13)
            return target - z[0] - v * z[1]

        for i in range(4):
            l[7 + i] = d.get(remainder(), 3 - i)
        for j in (1, 2):
            rem = remainder()
            h, b = d.get(rem, 3, j), d.get(rem, 2, j)
            m = (h - 2 * v * b) * d.inv(disc) % p
            l[1 + 2 * j] = m
            l[2 + 2 * j] = (2 * b - 4 * x * m) % p
            l[10 + j] = d.get(remainder(), 0, j)
        raw = remainder()
        return l, (k * d.get(raw, 1, 2) - n * d.get(raw, 1, 1)) % p, raw

    q = trial(0)[1]
    c = -q * d.inv(trial(1)[1] - q) % p
    l, _, raw = trial(c)
    assert all(d.layer(raw, j) == 0 for j in range(3))
    return l


def at_zero(S, l):
    s, F, G = S
    A = d.jac(lambda z: d.low(d.arm(s, z, [0] * 13)[0]), l)
    q = d.arm(s, l, [0] * 13)[1]
    r, det = d.solve(A, d.low(F + s[8] * G - q))
    assert det
    return r


def secant(shared, first, second):
    v, l = first
    w, m = second
    p = d.p
    slope = [(b - a) * d.inv(w - v) % p for a, b in zip(l, m, strict=True)]
    c = [(a - v * b) % p for a, b in zip(l, slope, strict=True)]
    return shared + c + slope + [(v + w) % p, v * w % p]


def shape(vec):
    G = d.factors(vec)[1]
    return [d.get(G, i) for i in (4, 3, 2, 1)]


def lifted(vec):
    return d.rows(vec) + shape(vec)


def kernel_second(vec, Z):
    p = d.p
    vand = nmod_mat([[pow(t, j, p) for j in range(15)] for t in range(15)], p)
    Y = nmod_mat(
        [
            lifted([(a + t * z) % p for a, z in zip(vec, Z, strict=True)])
            for t in range(15)
        ],
        p,
    )
    R = vand.inv() * Y
    assert all(not R[14, i] for i in range(43))
    return [R[2, i] for i in range(43)]


def rank_test(vec, Z=None):
    p = d.p
    allrows = d.jac(lifted, vec)
    mat = nmod_mat(allrows[:39], p)
    D = nmod_mat(allrows[39:], p)
    if Z is not None:
        z = nmod_mat(39, 1, Z, p)
        assert (
            mat.rank() == 38
            and not any((mat * z).entries())
            and not any((D * z).entries())
        )
        new = kernel_second(vec, Z)
        for i in range(39):
            mat[i, 37] = new[i]
        for j in range(4):
            D[j, 37] = new[39 + j]
    assert mat.det()
    inv = mat.inv()
    S = D * inv
    cols = nmod_mat([[S[i, j] for j in wcols] for i in range(4)], p)
    return int(mat.det()), cols, [int(inv[38 if Z is None else 37, i]) for i in wcols]


def confirm(S, vec):
    Y = d.output(vec)
    assert (d.layer(Y) - d.T**11).degree() <= 1
    assert d.layer(Y, 1).degree() <= 0 and d.layer(Y, 2).degree() <= 0
    assert d.get(Y, 9, 3) == 4
    a, b = d.factors(vec)
    assert all(
        d.layer(a, i) == d.layer(S[1], i) and d.layer(b, i) == d.layer(S[2], i)
        for i in range(3)
    )
    return [d.get(Y, i, 3) for i in range(9)]


def minor(S):
    return nmod_mat([[S[i, j] for j in range(4)] for i in range(4)], d.p)


def energies(roots, A, C, contact=False):
    # Fix the shape and the line. All constant cubic expressions are
    # affine in alpha, lambda and ell. Recover the rows from four trials.
    p = d.p
    cols = []
    for k, n, ell in [(1, 0, 0), (2, 0, 0), (1, 1, 0), (1, 0, 1)]:
        S = base(k, n, ell)
        a, b = 0, 0
        if contact:
            l = mark(S, 0, A)
            r = at_zero(S, l)
            assert r[0] == C
            m = d.arm(S[0], l, r)
            a, b = d.get(m[0], 0, 3), d.get(m[1], 0, 3)
        current = []
        for u in roots:
            v = d.inv(u)
            cur = mark(S, v, (A + C * v) % p)
            x0, x1, _, _ = d.arm(S[0], cur, [0] * 13)
            current.append((d.get(x0 + v * x1, 0, 3) - a - v * b) % p)
        cols.append(current)
    A0 = []
    b0 = []
    for i, u in enumerate(roots):
        x, y, z, w = [a[i] for a in cols]
        alpha, lam, ell = (y - x) * d.inv(7) % p, (z - x) % p, (w - x) % p
        rhs = (alpha - x) % p
        if contact:
            A0.append([alpha, lam, ell])
            b0.append(rhs)
        else:
            A0.append([1, d.inv(u), -alpha, -lam, -ell])
            b0.append(-rhs)
    vals, det = d.solve(A0, b0)
    print("Direct linear solve", vals, "det", det)
    assert det
    return vals[-3:]


def five():
    p = 1583
    init(p)
    ell = (
        21885999187235782050685213399843 * d.inv(469971783019881536817033797263528) % p
    )
    S = base(305, 914, ell)
    A, C = 31 * d.inv(100) % p, -2 * d.inv(5) % p
    roots = [783, 801, 831, 884, 1476]
    al, la, el = energies(roots, A, C)
    assert (
        al
        == 305**3 % p
        == 717646291492537771158176896608 * d.inv(58746472877485192102129224657941) % p
    )
    assert (
        la
        == 305 * 914 % p
        == -8617492270331636705560611251937
        * d.inv(117492945754970384204258449315882)
        % p
    )
    assert el == ell
    arms = []
    for u in roots:
        v = d.inv(u)
        arms.append((v, mark(S, v, (A + C * v) % p)))
    results = {}
    dets = []
    seen = []
    for i, j in combinations(range(5), 2):
        vec = secant(S[0], arms[i], arms[j])
        seen.append(confirm(S, vec))
        det, D, _ = rank_test(vec)
        results[i, j] = D
        dets.append(det)
    assert len(set(map(tuple, seen))) == 1
    assert dets == [366, 664, 85, 343, 534, 127, 464, 1206, 1161, 1429]
    print("Five finite marks, all ten secants regular", dets)
    normals = []
    for i, j, k in combinations(range(5), 3):
        D = results[i, j] - results[i, k]
        assert D.rank() == 1
        w = next(row for row in D.tolist() if any(row))
        normals.append(w)
    restriction = [row[:3] for row in normals]
    assert nmod_mat(restriction, p).rank() == 3
    triples = list(combinations(range(5), 3))
    for i, j in combinations(range(10), 2):
        assert nmod_mat([restriction[i], restriction[j]], p).rank() == 2
    count = 0
    for block in combinations(range(10), 3):
        k = len(set.union(*(set(triples[i]) for i in block)))
        m = nmod_mat([restriction[i] for i in block], p).rank()
        assert m == k - 2
        count += int(m == 3)
    assert count == 100
    print(
        "First three target columns: all 45 normal pairs independent, 100 independent triples"
    )


def joint():
    p = 101
    init(p)
    k = pow(10, pow(3, -1, 100), p)
    n = 10 * d.inv(k) % p
    S = base(k, n, 52)
    A = (-1 - 52) % p
    l = mark(S, 0, A)
    r = at_zero(S, l)
    C = r[0]
    assert energies([15, 75, 97], A, C, True) == [10, 10, 52]
    double = S[0] + l + r + [0, 0]
    value = confirm(S, double)
    det, D, normal = rank_test(double)
    normals = [normal]
    derivatives = [minor(D)]
    assert (A, C, det) == (48, 84, 9)
    print("Double mark", A, C, "det", det, "W", value)
    arms = []
    for u in (15, 75, 97):
        w = d.inv(u)
        arms.append((w, mark(S, w, (A + C * w) % p)))
    dets = []
    for w, t in arms:
        x = secant(S[0], (0, l), (w, t))
        v = [(a - b) % p for a, b in zip(r, x[24:37], strict=True)]
        z = [0] * 11 + v + [-a * d.inv(w) % p for a in v] + [1, w]
        assert confirm(S, x) == value
        det, D, normal = rank_test(x, z)
        dets.append(det)
        normals.append(normal)
        derivatives.append(minor(D))
    assert dets == [83, 37, 27]
    print("Mixed determinants", dets)
    h = nmod_mat([row[:4] for row in normals], p)
    inv = nmod_mat(d.jac(d.rows, double), p).inv()
    ds = [int(inv[37, i]) for i in wcols]
    rows5 = normals + [ds]
    h5 = nmod_mat([r[:5] for r in rows5], p)
    assert int(h.det()) == 20 and int(h5.det()) == 5
    print(
        "Four normals on four columns",
        h.det(),
        "adding sigma on five columns",
        h5.det(),
    )
    dets = []
    for a, b in combinations(arms, 2):
        x = secant(S[0], a, b)
        assert confirm(S, x) == value
        det, D, _ = rank_test(x)
        dets.append(det)
        derivatives.append(minor(D))
    assert dets == [80, 2, 97]
    print("Finite determinants", dets)
    for i, j in combinations(range(7), 2):
        diff = derivatives[i] - derivatives[j]
        assert diff.rank() > 0
        tangent = nmod_mat([ds[:4], normals[0][:4]] + diff.tolist(), p)
        assert tangent.rank() >= 3
    print(
        "All 21 shape differences nonzero on the first four columns and on their double-infinite tangent"
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    five()
    joint()
    print("PASS")
