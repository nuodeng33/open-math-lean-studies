"""B nine-row rank checks at the homogeneous target, python-flint."""

from flint import fmpq, fmpq_mat, fmpq_mpoly_ctx

ctx = fmpq_mpoly_ctx.get(["t", "e", "s", "w", "d", "v", "u", "o", "b"], "lex")
one = ctx.constant(1)
z = ctx.constant(0)
t, e, s, w, d, v, u, o, b = ctx.gens()


def verify_sign(A, arc_solver=None):
    k = -3 * A * one / 2
    l = -3 * b / 2
    h = 10 * A * b
    chi = 5 * A * b / 2
    p = [
        t,
        e,
        s,
        o + k * d + l * (v - 2 * k * u),
        w,
        d,
        v,
        -A * b / 2,
        u,
        -b / 2,
        -A * one / 2,
        z,
        one,
    ]
    r = [one]
    for i in range(1, 30):
        r.append(-sum(p[12 - j] * r[i - j] for j in range(1, min(i, 12) + 1)))
    m = [sum(r[i - j] * r[j] for j in range(i + 1)) for i in range(14)]
    F = [
        r[21],
        r[22],
        r[23],
        r[25],
        r[26] + k * r[24],
        r[27] + l * r[24],
        r[29] - 2 * k * l * r[24],
    ]
    U = o - 2 * A * k * k * l + b * l * l + chi * k * k
    H = h * (m[13] + k * m[11] + l * m[10]) + U * m[9]
    D = [
        z,
        m[7] * h - 5 * b * m[9] / 2,
        m[6] * h - 5 * A * m[9] / 2,
        chi * h,
        m[4] * h - m[9],
        b * h,
        A * h,
        z,
        h,
    ]

    def val(i):
        if 0 <= i <= 8:
            return D[i]
        return z

    def G(i):
        return h**3 * r[20 - i] - sum(
            D[j] * (h**2 * p[i - j] + m[9] * val(i - j))
            for j in range(max(0, i - 12), min(i + 1, 9))
        )

    r12 = G(12)
    r10 = G(10) - r12 * p[10]
    r9 = G(9) - r12 * p[9]

    def GG(i):
        return h * (G(i) - r12 * p[i]) - r10 * D[i - 2] - r9 * D[i - 1]

    def SS(i):
        return val(i - 4) + k * val(i - 2) + l * val(i - 1) - h * p[i]

    def pair(fn):
        return tuple(fn(i) - fn(8) * j for i, j in ((6, A * one), (5, b), (3, chi)))

    s6, s5, s3 = pair(SS)
    g6, g5, g3 = pair(GG)
    M5 = g5 * s6 - g6 * s5
    M3 = g3 * s6 - g6 * s3
    assert GG(7) == h**3 * H
    if arc_solver is not None:
        F1, J1, guard = arc_solver(A, b, list(ctx.gens()[:8]), True)
        assert F1 == F + [H]
        assert J1 == [[f.derivative(i) for i in range(8)] for f in F1]
        assert guard == [M5, M3, h**4 * s6, m[9]]
        for f in guard + F1:
            assert max(sum(m) for m in f.to_dict()) <= 14
            assert sum(abs(c) for c in f.to_dict().values()) <= 10**12
    roots = [
        [
            -10584704797340,
            5512799205389,
            14974306364540,
            -11983774127414,
            -12030047982815,
            19498908458926,
            34237647712052,
            -101242407243911,
            -51755719806470,
        ],
        [
            -1261298505371,
            3337848470040,
            -4302665625965,
            9280313301725,
            7657141637591,
            7626751772065,
            -2766361104034,
            4272768449232,
            1837444918970,
        ],
    ]
    if A < 0:
        roots = [
            [
                2418260655242,
                -10021283569414,
                4079096844718,
                5664173653749,
                -2338875727244,
                27730213369710,
                21530231390645,
                -3400410349251,
                -15490735041270,
            ],
            [
                -10828581452550,
                1355213334411,
                -15679410586862,
                10895311781238,
                10608167516231,
                15326069359900,
                -3747461799123,
                23245476721305,
                -16475676593471,
            ],
        ]

    def check(i):
        pp = F + [H, [M5, M3][i]]
        others = [s6, [M3, M5][i], h, m[9]]
        vars = len(pp)
        dp = [[f.derivative(j) for j in range(vars)] for f in pp]

        def evalp(x):
            return (
                fmpq_mat([[f(*x)] for f in pp]),
                fmpq_mat([[g(*x) for g in row] for row in dp]),
            )

        x = [fmpq(v, 10**14) for v in roots[i]]
        q = 10**70
        for _ in range(4):
            y, J = evalp(x)
            dx = J.solve(y)
            x = [fmpq(int((x[j] - dx[j, 0]) * q), q) for j in range(vars)]
        y, J = evalp(x)
        B = J.inv()
        assert max(abs(t) for t in x) < fmpq(3, 2)
        assert max(abs(v[0]) for v in y.tolist()) < fmpq(1, 10**60)
        assert (
            max(sum(abs(B[ii, j]) for j in range(vars)) for ii in range(vars)) < 10**4
        )
        assert min(abs(f(*x)) for f in others) > fmpq(1, 10**6)
        assert max(sum(m) for f in pp + others for m in f.to_dict()) <= 14
        assert (
            max(sum(abs(c) for c in f.to_dict().values()) for f in pp + others) < 10**9
        )
        # sup norm bounds on ball radius 10^-30, all |coordinates|<=2
        rad = fmpq(1, 10**30)
        assert 10**4 * fmpq(1, 10**60) < rad / 2
        assert 10**4 * 10**9 * 14**2 * 2**14 * rad < fmpq(1, 2)
        assert 10**9 * 14 * 2**14 * rad < fmpq(1, 10**7)
        print(A, ("M5", "M3")[i], "simple rank-nine root and four guards OK")

    check(0)
    check(1)


if __name__ == "__main__":
    verify_sign(1)
    verify_sign(-1)
