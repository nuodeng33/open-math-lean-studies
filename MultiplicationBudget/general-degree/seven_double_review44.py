"""Exact checks for the two-position real chart. No project imports."""

from flint import fmpq_mpoly_ctx

names = """eps Z A B C nu h v b j k s L R c0 c1 r0 r1
x0 x1 y0 y1 p0 p1 q0 q1 al0 al1 be0 be1
d2 d3 d5
l0 l1 g0 g1 n0 n1 m0 m1 f0 f1 d0 d1 t0 t1
P M oldH oldT""".split()  # noqa: SIM905
ctx = fmpq_mpoly_ctx.get(tuple(names))
(
    e,
    Z,
    A,
    B,
    C,
    nu,
    h,
    v,
    b,
    j,
    k,
    s,
    L,
    R,
    c0,
    c1,
    r0,
    r1,
    x0,
    x1,
    y0,
    y1,
    p0,
    p1,
    q0,
    q1,
    al0,
    al1,
    be0,
    be1,
    dd2,
    dd3,
    dd5,
    l0,
    l1,
    g0,
    g1,
    n0,
    n1,
    m0,
    m1,
    f0,
    f1,
    d0,
    d1,
    t0,
    t1,
    P,
    M,
    oldH,
    oldT,
) = ctx.gens()
one = ctx.constant(1)
zero = ctx.constant(0)


def plus(*args):
    return [sum(row, zero) for row in zip(*args, strict=True)]


def sc(c, A0):
    return [c * x for x in A0]


def product(F, G, rule):
    """Use the rank-four algebra in U with Z retained in the base ring."""
    # Horner evaluation of F times G modulo the monic quartic.
    out = sc(F[3], G)
    for v0 in reversed(F[:3]):
        out = plus([zero, *out[:3]], sc(out[3], rule), sc(v0, G))
    return out


def split(F):
    out = [{} for _ in range(25)]
    for j0, v0 in enumerate(F):
        for ex, r0 in v0.terms():
            i = ex[1]
            out[4 * i + j0][(ex[0], 0, *ex[2:])] = r0
    return [ctx.from_dict(o) for o in out]


def join(arr):
    return [
        sum((v0 * Z**i for i, v0 in enumerate(arr[j0::4])), zero) for j0 in range(4)
    ]


def coeff(x0, k0):
    return ctx.from_dict({(0, *ex[1:]): val for ex, val in x0.terms() if ex[0] == k0})


def evenchart():
    # D_2, D_3, D_5 are actual upper errors from the ordinary target.
    D2, D3, D5 = dd2 * e**7, dd3 * e**7, dd5 * e**6
    du = (D2 - 4 * e * h) / 3
    dv = (D3 - 4 * e * v) / 3
    w = e**2 * h * v + (D5 + 3 * du * dv - D2 * D3) / 4
    H = [Z**2, e * v * Z, e * h * Z, w]
    T = [
        Z**3,
        (e * v + dv) * Z**2 + j * Z,
        (e * h + du) * Z**2 + b * Z,
        (w + e * h * dv + e * v * du) * Z + e * k,
    ]
    S = 1 + s * e
    t = e * L - S
    a = e * R - S * t
    rule = [e * nu * Z, zero, A, zero]

    def arm(i, d, c, y, x, r, q, p, al, be):
        cv = [c * Z, y, x, zero]
        ev = [r * Z, q, p, zero]
        return plus(
            product(H, plus(H, cv), rule),
            sc(e, product(T, plus(sc(d, H), ev, sc(e * i * a, T)), rule)),
            sc(al, T),
            sc(be, H),
        )

    arr0 = split(arm(0, S, c0, y0, x0, r0, q0, p0, al0, be0))
    arr1 = split(arm(1, t, c1, y1, x1, r1, q1, p1, al1, be1))
    # Positions 0 and 1 in the affine interpolation. Treat full lower
    # entries as independent, with the large opposite terms +/-P/e at W.
    lower0 = [l0, t0, M, d0, g0, m0, n0]
    lower1 = [l1, t1, M, d1, g1, m1, n1]
    a0e = sc(e, lower0 + [arr0[7], f0, *arr0[9:]])
    a1e = sc(e, lower1 + [arr1[7], f1, *arr1[9:]])
    a0e[2] += P
    a1e[2] -= P
    # e^2 times the full output, after first dividing by kappa.
    out = plus(
        product(join(a0e), join(a1e), rule), sc(e**2 * oldH, H), sc(e**2 * oldT, T)
    )
    return arr0, arr1, out


def collect(res):
    out = [{} for _ in range(45)]
    for j0, v0 in enumerate(res):
        for ex, r0 in v0.terms():
            i = ex[1]
            out[4 * i + j0][(ex[0], 0, *ex[2:])] = r0
    return [ctx.from_dict(o) for o in out]


Xvars = (h, b, x0, x1, p0, p1)
Yvars = (v, j, k, y0, y1, q0, q1)
Dvars = (d0, d1)
mvars = (m0, m1)
nvars = (n0, n1)
Svar = (t0, t1)
ix = {w: n for n, w in enumerate(names)}


def idx(*args):
    return tuple(ix[str(a)] for a in args)


iX, iY, iD, im, inn, iS = (idx(*aa) for aa in (Xvars, Yvars, Dvars, mvars, nvars, Svar))


def degree(ex, ixs):
    return sum(ex[i] for i in ixs)


def each(x, offset, check, tag):
    for ex, q in x.terms():
        val = ex[0] - offset
        if not check(val, ex):
            raise AssertionError((tag, val, str(ctx.from_dict({ex: q}))))


def core(arr0, arr1, out):
    def hasY(ex):
        return degree(ex, iY) > 0

    for i, arr in enumerate([arr0, arr1]):
        for n, d, odd in [
            (7, 1, True),
            (9, 1, True),
            (10, 1, False),
            (11, 1, True),
            (13, 1, True),
            (14, 1, False),
            (15, 3, True),
            (16, 1, False),
            (17, 2, True),
            (18, 2, False),
            (19, 4, True),
            (20, 5, False),
            (21, 3, True),
            (22, 3, False),
        ]:
            lead = {
                9: [y0, y1][i],
                10: [x0, x1][i],
                16: one,
                20: [1 + s * e, e * L - 1 - s * e][i] * e,
            }.get(n, zero)
            each(
                arr[n] - lead,
                d,
                lambda v0, ex, odd=odd: v0 >= 0 and (not odd or v0 >= 4 or hasY(ex)),
                ("block", i, n),
            )
        assert not arr[23]
        assert arr[24] == i * e**2 * (e * R - (1 + s * e) * (e * L - 1 - s * e))
        for n, grp, order in [(5, iY, 4), (6, iX, 1), (3, iY, 4)]:
            each(
                arr[n],
                1 if n == 3 else 0,
                lambda t, ex, gr=grp, k=order: t >= 0 and (t >= k or degree(ex, gr)),
                ("lower", i, n),
            )
    print("All factor block orders, including prefix errors and cubic entries")
    leading = {
        38: (3, 3 * b + p0),
        37: (3, 3 * j + q0),
        35: (4, 3 * k + h * j + v * b - v * p0 - h * q0),
        34: (2, x0 + p1 - p0),
        33: (2, y0 + q1 - q0),
        30: (1, 4 * h + p0 + p1 + x1 - x0),
        29: (1, 4 * v + q0 + q1 + y1 - y0),
        26: (0, x0 + x1),
        25: (0, y0 + y1),
    }

    def triangular(v0, ex):
        return v0 >= 0 and (
            v0 >= 4
            or hasY(ex)
            or (v0 >= 1 and (degree(ex, im) + degree(ex, iD)))
            or (v0 >= 2 and degree(ex, iS))
        )

    for n, (d, lead) in leading.items():
        term = out[n] - e ** (2 + d) * lead
        each(term, 2 + d, lambda p, ex: p >= 1, ("leading", n))
        if n % 2:
            each(term, 2 + d, triangular, ("odd", n))
        if n == 35:
            each(term, 2 + d, lambda p, ex: p >= 4 or hasY(ex), ("k", n))
    for n, d, lead in [(27, 2, d0), (23, 1, d1 - d0)]:
        each(out[n] - e ** (2 + d) * lead, 2 + d, triangular, ("cubic", n))
    print(
        "All nine principal upper rows and both triangular cubic rows with arbitrary lower data"
    )

    def mr(v0, ex):
        return v0 >= 0 and (
            v0 >= 4
            or hasY(ex)
            or (v0 >= 1 and (degree(ex, im) + degree(ex, iD) + degree(ex, iS)))
        )

    def nr(v0, ex):
        return v0 >= 0 and (v0 >= 1 or degree(ex, iX) or ex[ix["P"]])

    def sr(v0, ex):
        return v0 >= 0 and (
            v0 >= 4
            or hasY(ex)
            or degree(ex, im)
            or degree(ex, iD)
            or (v0 >= 1 and degree(ex, iS))
        )

    def yr(v0, ex):
        return v0 >= 0 and (
            v0 >= 2
            or hasY(ex)
            or degree(ex, iD)
            or (degree(ex, iS) and (degree(ex, iX) or v0 >= 1))
            or (degree(ex, im) and degree(ex, inn))
        )

    each(out[21] - e**2 * (m0 + m1), 2, mr, "row 21")
    each(out[22] - e**2 * (n0 + n1), 2, nr, "row 22")
    each(out[17] - e**2 * (t0 + t1), 2, sr, "row 17")
    each(out[11] - e * P * (y1 - y0), 2, yr, "row 11")
    each(out[3] - e * P * (t1 - t0 + A * (d1 - d0)), 2, lambda v0, ex: v0 >= 0, "row 3")
    print("Early bounds for rows 21, 22, 17, 11 and 3")


def weight(out):
    # P=eps L, |P|=tau/rho. For the intermediate estimate symbols carry
    # powers of rho and X+tau/rho. At the last step they carry rho and tau/rho.
    tmap = list(ctx.gens())
    tmap[ix["t1"]] = t1 - t0

    def only(poly):
        return poly.compose(*tmap)

    def weights(last, bar, n, lead, r, y):
        wx = [(0, 0)] * len(names)
        wx[0] = (1, 1)
        wx[ix["P"]] = (0, 1)
        wx[ix["M"]] = (0, int(bar))
        wx[ix["t0"]] = (1, 0)
        wx[ix["t1"]] = (2, 1)
        for i in iX:
            wx[i] = (int(last), 1)
        for i in iY + iD:
            wx[i] = (2 + int(last), 1)
        for i in im:
            wx[i] = (2, 1)
        for i in inn:
            wx[i] = (0, 1)
        nz = [i for i, w in enumerate(wx) if w != (0, 0)]

        def ok(_, ex):
            # Divide by eps^2 before replacing tau/rho by its upper bound
            # X+tau/rho. No negative power of tau/rho may remain.
            assert ex[0] + ex[ix["P"]] >= 2
            return all(
                sum(wx[i][j] * ex[i] for i in nz) >= bound + 2
                for j, bound in enumerate((r, y))
            )

        expr = only(out[n] - lead)
        each(expr, 2, ok, ("weighted", n))

    weights(False, False, 3, e * P * (t1 - t0), 1, 0)
    weights(False, False, 9, e**2 * (f0 * t1 + f1 * t0), 2, 1)
    weights(False, False, 18, 2 * e**2 * M, 0, 1)
    weights(False, True, 10, e * P * (f1 - f0 + A * (x1 - x0)), 0, 1)
    print("Intermediate estimates in rows 3, 9, 18, 10 at arbitrary tau/rho")
    weights(True, True, 21, e**2 * (m0 + m1 - 2 * e * t0), 3, 1)
    weights(True, True, 22, e**2 * (n0 + n1 - 2 * P), 1, 1)
    weights(True, True, 7, e * P * (m1 - m0) + e**2 * t0 * (n1 - n0), 2, 1)
    print("Final even rows 21, 22, 7 with one extra power of rho")


def purezero(arr0, arr1, rows):
    # The unrescaled table at X^4. Write reduced constant W coefficients
    # as M +/- P/e. Initially M=O(1/tau), P=O(1), n_i,m_i=O(1/sqrt(tau)).
    ip = ix["P"]
    ibar = ix["M"]
    imix = im + inn

    def step(n, d, leading, positive):
        p = (rows[n] - e ** (d + 2) * leading).subs({"A": 0})

        def good(v0, ex):
            return 2 * (v0 - ex[ibar]) - degree(ex, imix) >= int(positive)

        each(p, d + 2, good, ("unrescaled X^4", n))

    # Entries of degree below four may be large here. The two unknown
    # cubics are linear, with the following leading matrix independent
    # of the remaining data.
    for n, d, lead in [(27, 2, d0), (23, 1, d1 - d0)]:
        each(rows[n], 2 + d, lambda v0, ex: degree(ex, iD) <= 1, ("linear", n))
        p = rows[n] - e ** (2 + d) * lead
        each(p, 2 + d, lambda v0, ex: not degree(ex, iD) or v0 >= 1, ("pivot", n))
        term = coeff(rows[n], 2 + d)
        each(
            term, 0, lambda _, ex: degree(ex, imix + (ip, ibar)) == 0, ("cubic data", n)
        )
        step(n, d, term, True)
        assert not coeff(p, 2 + d).subs(dict.fromkeys((names[i] for i in iY), 0))
    for n, d, lead in [
        (37, 3, 3 * j + q0),
        (33, 2, y0 + q1 - q0),
        (29, 1, 4 * v + q0 + q1 + y1 - y0),
        (25, 0, y0 + y1),
    ]:
        step(n, d, lead, True)
    step(21, 0, m0 + m1, False)
    step(22, 0, n0 + n1, False)
    for arr in (arr0, arr1):
        assert not coeff(arr[5], 0).subs({"j": 0})
    print(
        "X^4: cubic pivots, odd leading rows and bounded sums at the square-root scale"
    )

    # With the constant W coefficients now bounded, write P=O(tau).
    # The m_i,d_i and all odd high coefficients tend to zero.
    def low(n, lead, vanish):
        rest = (rows[n] - e**2 * lead).subs({"A": 0})

        def ok(v0, ex):
            net = 2 * (v0 + ex[ip]) - degree(ex, inn)
            return net > 0 or (net == 0 and (not vanish or degree(ex, iY + im + iD)))

        each(rest, 2, ok, ("X^4 reduced", n))

    low(17, t0 + t1, True)
    low(7, n1 * t0 + n0 * t1, False)
    low(3, zero, False)
    # Slot 3 has no term independent of t_0,t_1,d_0,d_1 at epsilon=0.
    each(
        rows[3].subs({"A": 0, "t0": 0, "t1": 0, "d0": 0, "d1": 0}),
        2,
        lambda v0, ex: v0 > 0,
        "X^4 cubic readouts",
    )
    # If n_i and m_i are bounded, the W sum 2M is bounded by slot 18
    # without using boundedness of M.
    term = (rows[18] - 2 * e**2 * M).subs({"A": 0})
    each(term, 2, lambda v0, ex: v0 >= ex[ibar], "X^4 row 18")
    print("X^4: low equations in rows 17, 7, 3 and the W sum from row 18")


def even():
    a0, b0, res = evenchart()
    out = collect(res)
    core(a0, b0, out)
    weight(out)
    purezero(a0, b0, out)


def usualchart():
    # mu = nu arbitrary, including the nilpotent and the homogeneous tables.
    H = [Z**2, e * v * Z, e * h * Z, 7 * e**2 * h * v / 3]
    T = [
        Z**3,
        -e * v * Z**2 / 3 + j * Z,
        -e * h * Z**2 / 3 + b * Z,
        -(e**2) * h * v * Z / 3 + e * k,
    ]
    S = 1 + s * e
    t = e * L - S
    a = e * R - S * t
    rule = [C + nu * Z, B, A, zero]

    def arm(i, sig, c, y, x, r, q, p, al, be, l, t0, M, g, m, n, f, d):
        cv = [c * Z, y, x, zero]
        ev = [r * Z, q, p, zero]
        # N_i plus the four lower readouts, alpha_i old T retained explicitly.
        old = [f * Z**2 + g * Z + l, m * Z + t0, n * Z + M, d]
        return plus(
            product(H, plus(H, cv), rule),
            sc(e, product(T, plus(sc(sig, H), ev, sc(e * i * a, T)), rule)),
            sc(al, T),
            sc(be, H),
            old,
        )

    u0 = arm(0, S, c0, y0, x0, r0, q0, p0, al0, be0, l0, t0, M, g0, m0, n0, f0, d0)
    u1 = arm(1, t, c1, y1, x1, r1, q1, p1, al1, be1, l1, t1, P, g1, m1, n1, f1, d1)
    return (
        split(u0),
        split(u1),
        collect(plus(product(u0, u1, rule), sc(oldH, H), sc(oldT, T))),
    )


def sub(poly, terms):
    mapping = list(ctx.gens())
    for key, value in terms.items():
        mapping[ix[key]] = zero + value
    return poly.compose(*mapping)


def upper(rows):
    axes = [iX + inn, iY + im]
    leading = {
        38: (3, 3 * b + p0),
        37: (3, 3 * j + q0),
        35: (4, 3 * k + h * j + v * b - v * p0 - h * q0),
        34: (2, x0 + p1 - p0),
        33: (2, y0 + q1 - q0),
        30: (1, 4 * h + p0 + p1 + x1 - x0),
        29: (1, 4 * v + q0 + q1 + y1 - y0),
        26: (0, x0 + x1),
        25: (0, y0 + y1),
    }
    leadsub = {
        "x1": -x0,
        "y1": -y0,
        "p1": p0 - x0,
        "q1": q0 - y0,
        "b": -p0 / 3,
        "j": -q0 / 3,
        "h": (3 * x0 - 2 * p0) / 4,
        "v": (3 * y0 - 2 * q0) / 4,
    }
    S = p0 * y0 + q0 * x0
    cubics = {
        31: (3, -4 * p0 * q0 / 3),
        27: (2, d0 + 4 * p0 * q0 - 4 * S + 9 * x0 * y0 / 2),
        23: (1, -d0 + d1 - 4 * p0 * q0 / 3 + S - 2 * x0 * y0),
        19: (0, d0 + d1 - 2 * x0 * y0),
    }
    for n, (deg, w) in (leading | cubics).items():
        each(rows[n], deg, lambda v0, ex: v0 >= 0, ("order", n))
        term = coeff(rows[n], deg)
        if n in cubics:
            assert term.derivative("k") == 0
            term = sub(term, leadsub)
        assert term == w, (n, term - w)
        for j0, ax in enumerate(axes):
            if n in cubics or n == 35 or n % 2 == j0:

                def vanished(u, ex, ax=ax):
                    return u >= 2 or degree(ex, ax + iD + idx(k))

                each(rows[n], deg, vanished, ("two axes", n, j0))
        if n in cubics or n == 35:

            def high(u, ex):
                # k is to be counted at order four, not two.
                return (
                    u
                    + 2 * degree(ex, iX + iY + im + inn)
                    + 2 * ex[ix["k"]]
                    + 4 * degree(ex, iD)
                    >= 4
                )

            each(rows[n], deg, high, ("small pairs", n))
    print(
        "General table: all nine triangular and four cubic rows, both axis jets, origin orders"
    )
    for aint in [1, 2]:
        dct = {"k": 0, "d0": 0, "d1": 0}
        if aint == 1:
            c, d, wperp, lo, hi = y0, q0, one, M, P
            for i in iX + inn:
                dct[names[i]] = 0
        else:
            c, d, wperp, lo, hi = x0, p0, B, t0, t1
            for i in iY + im:
                dct[names[i]] = 0
        n = 23 - aint

        def evalrow(i, r, dct=dct):
            return sub(sub(coeff(rows[i], r), dct), leadsub)

        assert evalrow(n, 0) == evalrow(15, 0) == 0
        assert evalrow(n - 4, 0) == lo + hi - c**2 * wperp
        assert evalrow(11, 0) == c * (hi - lo)
        assert evalrow(n, 1) == hi - lo - wperp * (2 * d**2 - 3 * d * c + 3 * c**2) / 3
        assert sub(evalrow(15, 1), {str(c): 0}) == d * (lo - hi) / 3
    print("General table: both transverse coefficient systems with old readouts")


def flat(arr0, arr1):
    as1 = iX + iY + im + inn + idx(e)

    def jet(t):
        return ctx.from_dict(
            {ex: q for ex, q in t.terms() if degree(ex, as1) + 2 * degree(ex, iD) == 1}
        )

    # All mixed entries except the two active pairs and ZU,ZU^2 are
    # of smaller order. The pure coefficients at positive Z blocks
    # have no first-order contribution to the four tested projections.
    pert = [list(map(jet, aa)) for aa in (arr0, arr1)]
    rule = [C + nu * Z, B, A, zero]
    w0 = [Z**4 + l0, t0, M, zero]
    w1 = [Z**4 - l0, -t0, -M, zero]
    deriv = collect(
        plus(product(w0, join(pert[1]), rule), product(w1, join(pert[0]), rule))
    )
    for i, w in {
        21: m0 + m1 + (al0 + al1) * j - 2 * e * t0,
        22: n0 + n1 + (al0 + al1) * b - 2 * e * M,
        11: -2 * (t0 * x0 + M * y0),
        7: (m1 - m0 + (al1 - al0) * j) * M + (n1 - n0 + (al1 - al0) * b) * t0,
    }.items():
        value = sub(deriv[i], {"x1": -x0, "y1": -y0})
        assert value == w, (i, value - w)
    print("Flat tangent in slots 21, 22, 11, 7 retains alpha_i*(j,b)")
    for w in [1, 2]:
        c, d, fac = (y0, q0, one) if w == 1 else (x0, p0, B)
        base = -d / 3
        vel = (3 * c - 2 * d) / 4
        for i, arr in enumerate([arr0, arr1]):
            ch = {"k": 0, "d0": 0, "d1": 0}
            if w == 1:
                ch.update({"y1": -c, "q1": d - c, "v": vel, "j": base})
                for a in iX + inn:
                    ch[names[a]] = 0
            else:
                ch.update({"x1": -c, "p1": d - c, "h": vel, "b": base})
                for a in iY + im:
                    ch[names[a]] = 0
            sign = 1 - 2 * i
            for n, val in {
                12 + w: 2 * vel + sign * base + d - i * c,
                4 + 3 - w: fac * (sign * c * vel + base * (d - i * c)),
                8 + 3 - w: zero,
                11: zero,
                7: zero,
                3: zero,
            }.items():
                actual = sub(coeff(arr[n], 1), ch)
                assert actual == val, (n, w, i, actual - val)
    print(
        "Nonflat odd coefficients, both active choices including zero transverse Z^2 and cubic terms"
    )


def general():
    arr0, arr1, rows = usualchart()
    upper(rows)
    flat(arr0, arr1)


def label_checks():
    # Reduce the shifted coordinate in the original quartic algebra.
    rule = [C, B, A, zero]
    U = [zero, one, zero, zero]
    U2 = product(U, U, rule)
    U3 = product(U2, U, rule)
    W = plus(U2, [-A / 2, zero, zero, zero])
    K = C + A**2 / 4
    W2 = product(W, W, rule)
    W3 = product(W, W2, rule)
    W4 = product(W2, W2, rule)
    assert W2 == [K, B, zero, zero]
    assert W4 == plus(
        sc(2 * K, W2), sc(B**2, W), [A * B**2 / 2 - K**2, zero, zero, zero]
    )
    e1, e2, e3, z, t = x0, y0, p0, q0, R
    lhs = plus(
        sc(B * e1 - B * B * nu * t / 2, U), sc(B * e2 - nu * z, U2), sc(B * e3, U3)
    )
    rhs = plus(
        sc(B * e2 - K * e3 - nu * z, W),
        sc(e1 + A * e3 / 2 - B * nu * t / 2, W2),
        sc(e3, W3),
    )
    assert lhs[1:] == rhs[1:]
    # Parametrize the surface with free f, c and a. No extraction of roots.
    f, c, a, ell = f0, c0, l0, h
    vec = [f, c, zero, zero]
    X = product(vec, vec, rule)
    Y = product(vec, [a, ell * c, zero, zero], rule)
    _, v1, v2, v3 = product(X, Y, rule)
    z0 = f * c**3
    t = c**4
    assert v3 == a * c**3 + 3 * ell * z0
    assert v2 * t == ell * A * t * t + 3 * z0 * (v3 - 2 * ell * z0)
    assert v1 * t * t == ell * B * t**3 + (3 * v3 - 8 * ell * z0) * z0**2
    # With q=1/(1/2-theta), the limiting pole equation becomes q^2-2q-2=0.
    qq = Z
    assert qq**2 - 8 * qq * (qq / 2 - 1) + 4 * (qq / 2 - 1) ** 2 == -2 * (
        qq**2 - 2 * qq - 2
    )
    assert (
        16 * (2 * ell * A - nu) ** 2 * (ell * A + nu) - (6 * ell) ** 3 * B**2
        == 16 * ell**3 * (4 * A**3 - 27 * B**2 / 2) - 48 * ell * A * nu**2 + 16 * nu**3
    )
    print(
        "Shifted labels, both surface equations, pole signs and squared cubic-ray identity"
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    general()
    even()
    label_checks()
    print("PASS")
