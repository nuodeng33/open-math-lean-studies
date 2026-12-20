"""COMMON-PROJECTION.md: exact quadric calculation and two common projection boxes."""

from itertools import permutations
from pathlib import Path

from flint import fmpq as Q
from flint import fmpq_mat as Mat
from flint import fmpq_mpoly_ctx as CT
from flint import fmpz_mod_mpoly_ctx
from fourteen import B, G, K, L, S, U, V, W, a, b, divide, one, product, r, zero

if not __debug__:
    raise RuntimeError("Use assertions")

nu = V[42]
LOW = (7, 22, 24, 26, 27, 28, 30, 32, 33)
# S0, B3, B5, B7, B8, B9, B11, B13, B14.


def make_rows(*, details=False):
    """Use the same division as FOURTEEN, retaining the constant of N/q."""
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
    k = ell - q * U - p * W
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
    C = product(P, P)
    for i, z0 in enumerate(B):
        C[i] += z0
    for i, z0 in enumerate(product(S, m)):
        C[i] -= 2 * z0
    for i, z0 in enumerate(product(m, m)):
        C[i] -= K * z0
    assert not any(C[13:])

    assert C[11].derivative(1) == 2 * W and C[11].derivative(2) == 2 * U
    f = U * W - C[11] / 2
    assert f.degrees()[3] == 2
    assert f.derivative(3).derivative(3) == T
    assert f.derivative(0) == T / 8
    assert not any(f.degrees()[j] for j in (1, 2, 4, 22, 24, 26, 27, 28))
    E = {i: C[i] + 2 * nu * F[i] for i in (9, 7, 8, 5, 3)}
    assert not any(x.degrees()[j] for x in [f, *E.values()] for j in (25, 29, 31))
    a9, a7 = (E[i].derivative(4) for i in (9, 7))
    b9, b7 = (E[i].derivative(42) for i in (9, 7))
    d9, d7 = (E[i].subs({4: 0, 42: 0}) for i in (9, 7))
    assert E[7] == a7 * G + b7 * nu + d7 and E[9] == a9 * G + b9 * nu + d9
    D = a9 * b7 - a7 * b9
    A = b9 * d7 - b7 * d9
    N = a7 * d9 - a9 * d7
    assert b9 == 2 * (S[13] - b) and b7 == 2 * F[7]
    assert h == F[3] - D0[3] + L * Z[3] and k == h - (q + b) * U - (p + a) * W
    E5 = E[5] - Z[5] * E[8]
    E3 = E[3] - Z[3] * E[8]
    P5 = 2 * U * E5 - k * E[8]
    P3 = W * E3 - h * E5
    # Eliminate G,nu using the first two rows. The powers of D are at most 2.
    for i, row in [(24, P5), (22, P3)]:
        assert row.derivative(i) == (2 * U if i == 24 else W)
        assert all(x[4] + x[42] <= 2 and x[42] <= 1 for x in row.monoms())
        assert row.derivative(42).derivative(4) == zero
    assert not P5.derivative(22) and P3.derivative(24) == -h
    assert P5.derivative(27) == -2 * U * Z[5] - k
    assert C[8].derivative(27) == one
    assert f.derivative(3) == ell
    # h_p: the guard at the fourth product. h_L: the fifth-product guard.
    A0, B0 = 2 * W * Z[6] + k, 2 * U * Z[5] + k
    chi = 2 * U * W * Z[3] + k * h
    gL = chi - U * A0 * b - W * B0 * a + 4 * U * W * a * b
    assert gL == 2 * U * W * T + k * ell
    i0, j0 = 2 * W * (S[14] - a) - A0, 2 * U * (S[13] - b) - B0
    gp = chi - (A0 * j0 + B0 * i0) / 2 + i0 * j0
    assert gp == 2 * U * W * T + k * (2 * ell + k)
    assert not any(dep.degrees()[j] for dep in (D, A, N) for j in [22, 24, 27])
    # Linear equations at G infinity. If jointly satisfied, U=W=0 and ell=0.
    forms = (D, P5.derivative(4).derivative(4) / 2, P3.derivative(4).derivative(4) / 2)
    assert all(max(sum(m[1:4]) for m in form.monoms()) == 1 for form in forms)
    assert all(not any(form.degrees()[j] for j in LOW) for form in forms)
    assert all(not (form.subs({1: 0, 2: 0}) % ell.subs({1: 0, 2: 0})) for form in forms)
    rows = [[form.derivative(i) for i in (1, 2, 3)] for form in forms]
    det = sum(
        (-1) ** sum(p[i] > p[j] for i in range(3) for j in range(i + 1, 3))
        * rows[0][p[0]]
        * rows[1][p[1]]
        * rows[2][p[2]]
        for p in permutations(range(3))
    )
    assert det and not any(det.degrees()[j] for j in LOW)
    assert f.derivative(30) == -one / 2
    if details:
        return f, D, A, N, P5, P3, det, h, k, C, E, F, Z, T, ell
    return f, D, A, N, P5, P3, det, h, k


def support_check(f, D, A, N, P5, P3, det, h, _k):
    """Overestimate the support without forming the two large numerators."""

    def support(x):
        return {(m[1], m[2], m[3], bool(any(m[j] for j in LOW))) for m in x.monoms()}

    sa, sn, sd = map(support, (A, N, D))
    assert all(
        i + j + k <= n for ss, n in [(sa, 3), (sn, 4), (sd, 1)] for i, j, k, _ in ss
    )
    for row in (P5, P3):
        ss = set()
        for m in row.monoms():
            t = {(m[1], m[2], m[3], bool(any(m[j] for j in LOW)))}
            for factors in [sa] * m[4] + [sn] * m[42] + [sd] * (2 - m[4] - m[42]):
                t = {
                    (i + x, j + y, k + z, v or w)
                    for i, j, k, v in t
                    for x, y, z, w in factors
                }
            ss.update(t)
        for i, j, k, low in ss:
            assert i + j + k <= 7 and abs(i - j) <= 5
            if i + j + k == 7:
                assert i - j <= 3 and j - i <= 4
            if i + j + k == 7 or abs(i - j) == 5:
                assert not low
        print("Numerator support bound checked:", len(ss))


def prime_check(f, D, A, N, P5, P3, det, h, k):
    """Nonzero witnesses only. All supports used for degree bounds were checked over Q."""
    p = 1000003
    ctx = fmpz_mod_mpoly_ctx.get(("U", "W", "L"), p)
    u, w, l = ctx.gens()
    # Keep the rational denominators prime to p. Variables are those of fourteen.py.
    vals = [
        8,
        12,
        11,
        8,
        27,
        12,
        11,
        47,
        22,
        95,
        86,
        40,
        33,
        78,
        28,
        78,
        5,
        75,
        88,
        21,
        56,
        82,
        51,
        93,
        66,
        48,
        70,
        57,
        65,
        35,
        5,
        4,
        47,
        60,
        41,
    ]
    spec = {j: i for j, i in enumerate(vals) if j not in (1, 2, 3, 4)}

    def field(c):
        return int(c.p) * pow(int(c.q), -1, p) % p

    def constpoly(g):
        return ctx.from_dict(
            {m[1:4]: field(c) for m, c in g.subs(spec).to_dict().items()}
        )

    f, D, A, N, det, h, k = map(constpoly, (f, D, A, N, det, h, k))
    assert det and f.degrees()[2] == 2 and not f.gcd(f.derivative(2)).degrees()[2]
    assert k.derivative(1) and k.derivative(0) and h.derivative(0)

    def num(g):
        return sum(
            field(c)
            * u ** m[1]
            * w ** m[2]
            * l ** m[3]
            * A ** m[4]
            * N ** m[42]
            * D ** (2 - m[4] - m[42])
            for m, c in g.subs(spec).to_dict().items()
        )

    R5, R3 = map(num, (P5, P3))
    f2 = int(f.to_dict()[(0, 0, 2)])

    def leading(poly, degree):
        return sum(
            int(c) * u ** (2 * i + r) * w ** (2 * j + r) * pow(f2, j, p)
            for (i, j, r), c in poly.to_dict().items()
            if i + j + r == degree
        )

    top1, top2 = leading(R5, 7), leading(R3, 7)
    assert top1.gcd(top2) == u**3 * w**4
    assert leading(A, 3).gcd(leading(D, 1)) == 1
    for side, d in [(0, 4), (1, 3)]:

        def head(row, d=d, side=side):
            c = row.to_dict()

            def get(i, j, k):
                return int(c.get((i, j, k) if side == 0 else (j, i, k), 0))

            # (l^d, l z, z^2) in the U=1 or W=1 chart.
            v = sum(
                get(7 - d + j, j, d - 2 * j) * pow(f2, j, p) for j in range(d // 2 + 1)
            )
            return v % p, get(5, 0, 1), get(5, 0, 0)

        a, b, c = head(R5)
        x, y, z = head(R3)
        assert (a * y - b * x) % p and (b * z - c * y) % p and b and y
        print("Corner", side, "order", d, "rows", (a, b, c), (x, y, z))
    # D=0 determines W. Six simple base points in the affine part of UW=f.
    d1 = int(D.to_dict()[(0, 1, 0)])
    assert d1 and int(D.to_dict()[(1, 0, 0)]) and (vals[20] - vals[5]) % p
    w0 = (d1 * w - D) * pow(d1, -1, p)
    A0 = sum(int(c) * u**i * w0**j * l**r for (i, j, r), c in A.to_dict().items())
    R = (u * w0 - f).resultant(A0, 0)
    assert R.degrees() == (0, 0, 6) and R.gcd(R.derivative(2) * f) == 1
    print("Transversality checked mod", p, "with base resultant", R)

    # Independent projection to L on this specialization. Substituting
    # W=f/U and multiplying by U^5 makes both rows polynomials in U,L.
    def eliminate_w(row):
        ans = sum(
            int(c) * u ** (5 + i - j) * f**j * l**k
            for (i, j, k), c in row.to_dict().items()
        )
        assert ans.degrees() == (10, 0, 11)
        return ans

    q5, q3 = map(eliminate_w, (R5, R3))
    total = q5.resultant(q3, 0)
    denominator = f**25 * R**4
    reduced = total // denominator
    assert total == denominator * reduced and total.degrees() == (0, 0, 137)
    assert reduced.degrees() == (0, 0, 63)
    assert reduced.gcd(reduced.derivative(2) * f * R) == 1
    print("Independent resultant check: 137 - 50 - 24 = 63 distinct remaining roots")


# The two J15 charts and the same weighted derivative bound, with the extra 24x24 minors.
tags = [i for i in range(31) if i not in (0, 1, 2, 4)]


def amap():
    names = [
        "A",
        "B",
        "chi",
        "d",
        "f",
        "t6",
        "t5",
        "t3",
        "a",
        "b",
        "omega",
        "alpha",
        "v8",
        "v6",
        "v5",
        "v4",
        "v3",
        "v2",
        "v1",
        "v0",
        "q",
        "j",
        "n4",
        "n2",
        "n1",
        "r12",
        "r8",
    ]
    ctx = CT.get(names + ["X"], ordering="lex")
    (
        A,
        B,
        chi,
        d,
        f,
        t6,
        t5,
        t3,
        a,
        b,
        omega,
        alpha,
        v8,
        v6,
        v5,
        v4,
        v3,
        v2,
        v1,
        v0,
        q,
        j,
        n4,
        n2,
        n1,
        r12,
        r8,
        X,
    ) = ctx.gens()
    C = X**8 + A * X**6 + B * X**5 + chi * X**3
    T = (
        X**12
        + d * X**10
        + f * X**9
        + (chi + A * f + B * d - 2 * A * B) * X**7
        + t6 * X**6
        + t5 * X**5
        + t3 * X**3
    )
    e = X**4 + a * X**2 + b * X
    M = (
        (T + omega * C) * e
        + alpha * T
        + v8 * X**8
        + v6 * X**6
        + v5 * X**5
        + v4 * X**4
        + v3 * X**3
        + v2 * X**2
        + v1 * X
        + v0
    )
    N = q * T + j * C + n4 * X**4 + n2 * X**2 + n1 * X
    Y = M**2 - N**2 + r12 * T + r8 * C
    hp = chi - A * (f - B) - B * (d - A) + 2 * (d - A) * (f - B)
    hl = chi - A * b - B * a + 2 * a * b
    rx = CT.get(names, ordering="lex")

    def coeff(P, i=0):
        return rx.from_dict({m[:-1]: v for m, v in P.to_dict().items() if m[-1] == i})

    assert not coeff(Y, 31) and coeff(Y, 32) == 1
    F = [coeff(Y, i) for i in tags]
    guards = [coeff(g) for g in (hp, hl, q, b)]
    return F, guards


def bmap():
    ctx = CT.get(["s" + str(i) for i in range(27)] + ["X"], ordering="lex")
    s = ctx.gens()
    X = s[27]
    A, B, c4, chi, c2, c1, c0, d, f = s[:9]
    C = X**8 + A * X**6 + B * X**5 + c4 * X**4 + chi * X**3 + c2 * X**2 + c1 * X + c0
    M = X**12 + d * X**10 + f * X**9 + (chi + A * f + B * d - 2 * A * B) * X**7
    M += sum(t * X**i for t, i in zip(s[9:17], (8, 6, 5, 4, 3, 2, 1, 0)))
    q, u4, u2, u1 = s[17:21]
    U = q * C + u4 * X**4 + u2 * X**2 + u1 * X
    V = s[22] * X**4 + s[23] * X**2 + s[24] * X + s[25]
    U += s[21]
    Y = C * (M * M - U * U) + V * (M + U) + s[26] * C
    hp = chi - A * (f - B) - B * (d - A) + 2 * (d - A) * (f - B)
    rx = CT.get(["s" + str(i) for i in range(27)], ordering="lex")

    def coeff(P, i=0):
        return rx.from_dict({m[:-1]: v for m, v in P.to_dict().items() if m[-1] == i})

    assert not coeff(Y, 31) and coeff(Y, 32) == 1
    return [coeff(Y, i) for i in tags], [coeff(g) for g in (hp, q, B)]


def sig(z):
    return int(z > 0) - int(z < 0)


def grid(x, p=10**27):
    return Q(x.p * p // x.q, p)


def lip(f, v, r, k, w):
    # absolute-coefficient majorant differentiated at |v|+r*w.
    a = [abs(x) + r * y for x, y in zip(v, w)]
    b = Q(0)
    for m, c in f.to_dict().items():
        z, d, d2 = abs(c), 0, 0
        for x, y, ex in zip(a, w, m):
            for _ in range(ex):
                z, d, d2 = z * x, x * d + y * z, x * d2 + 2 * y * d
        b += d if k == 1 else d2
    return b


def check_box(F, guards, flags, seed, delta):
    J = [[g.derivative(i) for i in range(27)] for g in F]
    axis = 6
    target = [sig(axis) * int(i == abs(axis)) for i in tags]

    def lin(v):
        D = Mat([[d(*v) for d in row] for row in J])
        f = Mat([[g(*v) - t] for g, t in zip(F, target)])
        return D, f

    v = [Q(t, 10**11) for t in seed]
    D, f = lin(v)
    step = D.solve(f)
    v = [grid(t - step[j, 0]) for j, t in enumerate(v)]
    D, f = lin(v)
    B = D.inv()
    rows = B.tolist()
    b = B * f
    w = [max(Q(1, 1000), sum(map(abs, u))) for u in rows]
    w = [Q((z * 10**6).p // (z * 10**6).q + 1, 10**6) for z in w]
    r = 2 * delta
    h0 = [lip(g, v, r, 2, w) for g in F]
    H = max(sum(abs(e) * b0 for e, b0 in zip(row, h0)) / w0 for row, w0 in zip(rows, w))
    err = max(abs(b[i, 0]) / w[i] for i in range(27))
    margin = min(abs(g(*v)) / lip(g, v, r, 1, w) for g in guards)
    assert err < delta / 100 and r * H < Q(49, 100)
    assert margin > r
    assert all(sum(map(abs, u)) <= wi for u, wi in zip(rows, w))
    assert v[flags[2]] > r * w[flags[2]]
    row = [i for i in range(27) if tags[i] not in (6, 10, 12)]
    col = [i for i in range(27) if i not in flags]
    minor = Mat([[D[i, t] for t in col] for i in row])
    bound = r * max(
        sum(abs(a) * h0[l] for a, l in zip(r0, row)) / w[t]
        for t, r0 in zip(col, minor.inv().tolist())
    )
    assert bound < Q(1, 1000) and r * H < Q(1, 1000)
    print(
        "Full and projected inverse tests passed. Bounds times 10^6 below",
        int(r * H * 10**6) + 1,
        int(bound * 10**6) + 1,
    )


def projected_boxes():
    p = Path(__file__).resolve().parent.parent / "J15" / "axis-seeds.txt"
    seeds = {
        row.split()[0]: [int(t) for t in row.split()[2:]]
        for row in p.read_text(encoding="ascii").splitlines()
        if row.startswith(("A 6 ", "B 6 "))
    }
    for chart, flags in [("A", [8, 9, 20]), ("B", [0, 2, 17])]:
        F, guards = amap() if chart == "A" else bmap()
        check_box(F, guards, flags, seeds[chart], Q(1, 10**10))


def original_rows(f, D, A, N, P5, P3, det, h, k):
    """Check the elimination on actual A gates before discarding the three coefficients."""
    from flint import fmpq_poly as Poly

    x = Poly([0, 1])
    for m in (1, 2, 3, 4):
        d, t, chi = Q(2), Q(-3), Q(9)
        a0, b0, j, q = Q(-1), Q(3), Q(3), Q(m)
        C = x**8 + 5 * x**6 + 6 * x**5 + chi * x**3
        T = (
            x**12
            + d * x**10
            + t * x**9
            + (chi + 5 * t + 6 * d - 60) * x**7
            + x**6
            - 4 * x**5
            + 2 * x**3
        )
        e = x**4 + a0 * x**2 + b0 * x
        M = (
            (T - C) * e
            + T
            + x**8
            + 3 * x**6
            - x**5
            + x**4
            + 2 * x**3
            - 2 * x**2
            + 4 * x
            + 2
        )
        half = q * T + j * C + x**4 - x**2 + 2 * x
        y = M**2 - half**2 - 4 * T + 2 * C
        n = (half + 2 / q) / q
        s = x**16
        for i in reversed(range(15)):
            s += x**i * ((y - s**2)[16 + i] / 2)
        rem = (y - s**2) / q**2
        d0 = s // e
        z = s // e**2
        l = d0[8] - n[8]
        u = n[6] - d0[6] + l * z[6]
        w = n[5] - d0[5] + l * z[5]
        values = [
            q**2,
            u,
            w,
            l,
            n[4],
            b0,
            a0,
            *[s[i] for i in range(15)],
            *[rem[i] for i in range(3, 16)],
            *[Q(0)] * 7,
            n[0],
            *[Q(0)] * 3,
        ]
        assert len(values) == len(V)
        assert u * w * k(*values) * D(*values)
        assert u * w == f(*values) and h(*values) == n[3] - d0[3] + l * z[3]
        assert A(*values) == n[4] * D(*values) and N(*values) == n[0] * D(*values)
        assert not P5(*values) and not P3(*values)
        assert z[6] + k(*values) / (2 * w) == 5 and z[5] + k(*values) / (2 * u) == 6
        assert z[3] + k(*values) * h(*values) / (2 * u * w) == chi
        out = M**2 - (q * n) ** 2 + q**2 * ((y - M**2) / q**2 + n**2)[8] * C
        assert all(out[i] == y[i] for i in tags)
    print("Four original gate tests passed")


if __name__ == "__main__":
    rows = make_rows()
    support_check(*rows)
    prime_check(*rows)
    original_rows(*rows)
    assert 2 * 7 * 7 - 6 * 4 - (4 + 2) - (3 + 2) == 63
    projected_boxes()
