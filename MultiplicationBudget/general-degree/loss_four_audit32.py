"""Independent norm, root counts and zero-branch test for LOSS-FOUR-CRITICAL-32.
Place beside audit_vertical32.py in a checkout with its pinned history.
Run python -B loss_four_audit32.py [path-to-repo].
"""

import sympy as sp
from flint import fmpq as Q
from flint import fmpq_mat as Matrix
from flint import fmpq_poly as Poly
from flint import nmod_mat, nmod_poly

from audit_vertical32 import a, c, get_chart, l

s, t, z, u = sp.symbols("s t z u")
h, k, b0, r0, d0 = c[9:14]
p, q, r1, d1 = sp.symbols("p q r1 d1")
d7, d8 = sp.symbols("d7 d8")
C = [sp.S.One, sp.S.Zero, *c[2:]]
D = [sp.S.Zero] * 4 + [sp.S.One, sp.S.Zero, c[2] / 2, d7, d8, sp.S.Zero, p, q, r1, d1]


def product(x, y):
    return [sum(x[i] * y[j - i] for i in range(j + 1)) for j in range(14)]


def invert(x):
    out = [sp.S.One]
    for i in range(1, 14):
        out.append(-sum(x[j] * out[i - j] for j in range(1, i + 1)))
    return out


def labels():
    inv = invert(C)
    square = product(product(D, D), inv)
    cube = product(product(square, D), inv)
    line = [
        sp.expand(
            c0 + s * v - sp.Rational(3, 2) * s * s * b + sp.Rational(7, 2) * s**3 * r
        )
        for c0, v, b, r in zip(C, D, square, cube, strict=True)
    ]
    assert line[9] == h and line[10] == k + p * s
    b = sp.Rational(3, 2) * c[3] - 3 * d7
    r = sp.Rational(3, 2) * c[4] - 3 * d8 - 3 * c[2] ** 2 / 8
    d2 = sp.Rational(3, 2) * (c[2] * d7 - c[2] * c[3] + c[5])
    assert not sp.expand(line[11] - b0 - q * s - b * s**2)
    assert not sp.expand(line[12] - r0 - r1 * s - r * s**2 - 7 * s**3 / 2)
    assert sp.expand(line[13] - d0 - d1 * s - d2 * s**2) == 0
    return line, b, r


def draw_parameters(base, slope):
    # Ordinary line -> fourth-root base and tangent by two independent recurrences.
    def unpack(seq):
        return [sp.S.Zero] * 2 + list(map(sp.Rational, seq))

    U, V = unpack(base), unpack(slope)
    x = [sp.S.One] + [sp.S.Zero] * 13
    y = [sp.S.Zero] * 14
    for m in range(2, 14):
        square = product(x, x)
        x[m] = (U[m] - product(square, square)[m]) / 4
        y[m] = V[m] / 4 - product(product(square, x), y)[m]
    eq = list(zip(C, x, strict=True)) + list(zip(D, y, strict=True))
    sol = {d: v for d, v in eq if d.is_Symbol}
    assert all(d.xreplace(sol) == v for d, v in eq)
    return sol


def data(vv):
    vals = {v: sp.S.Zero for v in (*c[2:], d7, d8, p, q, r1, d1)}
    vals.update({v: sp.Rational(w) for v, w in vv.items()})
    return vals


def scalar():
    hh, pp, bb, kk, qq, rr = sp.symbols("hh pp bb kk qq rr")
    # Norm in the monic cubic algebra. Leading factor (-7)^2 is retained.
    cubic = 4 * hh + 6 * pp * u - 7 * u**3 + t * (6 * kk - 2 * rr * u**2)
    quad = 2 * hh + 8 * pp * u + 8 * bb * u**2 + t * (8 * kk + 8 * qq * u)
    block = [
        [sp.rem(quad * u**j, cubic, u).coeff(u, i) for j in range(3)] for i in range(3)
    ]
    R = sp.Poly(sp.expand(49 * sp.det(sp.Matrix(block))), t)
    assert not sp.expand(
        R.nth(0)
        - 8
        * hh
        * (
            49 * hh**2
            + 1024 * bb**3 * hh
            - 960 * bb**2 * pp**2
            - 1008 * bb * hh * pp
            + 1120 * pp**3
        )
    )
    return (hh, pp, bb, kk, qq, rr), [R.nth(i) for i in range(2)]


def faces(raw, b, r):
    inner = []
    tops = []
    D0 = []
    for pol, lo, hi in zip(raw, [1, 3, 4], [10, 12, 13], strict=True):
        loc = sp.Poly(
            sp.expand(pol.xreplace({l: 1 / t, a: z * t**7, s: u / t}) * t**lo), t
        )
        outer = sp.Poly(
            sp.expand(pol.xreplace({l: 1 / t, a: z / t**2, s: u / t**4}) * t**hi), t
        )
        inner.append((loc.nth(0), loc.nth(1)))
        assert not outer.nth(1)
        tops.append(outer.nth(0))
        D0.append(
            sp.Poly(
                sp.expand(pol.xreplace({a: z / t, s: u / t**2}) * t ** (hi // 2)), t
            ).nth(0)
        )
    f, g, j = tops
    expected = [
        (4 * z - 2 * h - 2 * p * u, -2 * k),
        (12 * z - 2 * h - 7 * u**3, -2 * r * u**2),
        (16 * z - 6 * h + 8 * b * u**2, 8 * q * u),
    ]
    for act, want in zip(inner, expected, strict=True):
        assert all(
            not sp.expand(left - right) for left, right in zip(act, want, strict=True)
        )
    F0 = 56 * z**5 + 8 * z**3 * u - 6 * z * u**2
    G0 = 280 * z**6 + 36 * z**4 * u - 18 * z**2 * u**2 - 7 * u**3
    assert D0[:2] == [F0, G0]
    assert sp.gcd(F0.subs(z, 1), G0.subs(z, 1)) == 1
    sub = sp.subresultants(f, g, u)
    d = sp.Poly(sub[-1], z, domain=sp.QQ)
    m = d.exquo(sp.Poly(z**3, z, domain=sp.QQ)).monic()
    assert m.degree() == 12 and m.nth(0) and m.gcd(m.diff()).degree() == 0
    lin = sp.Poly(sub[-2], u)
    assert lin.degree() == 1
    aa, bb = [sp.Poly(lin.nth(i), z, domain=sp.QQ) for i in (1, 0)]
    v = (-bb * aa.invert(m)) % m

    def subst(expr):
        return sp.Poly(expr.subs(u, v.as_expr()), z, domain=sp.QQ) % m

    assert subst(f).is_zero and subst(g).is_zero
    jac = subst(f.diff(z) * g.diff(u) - f.diff(u) * g.diff(z))
    test = subst(j)
    assert jac.gcd(m).degree() == test.gcd(m).degree() == 0
    norm = sp.resultant(m.as_expr(), test.as_expr(), z)
    assert norm > 0
    print(
        "Inner powers, absence of first outer correction, twelve simple exterior points"
    )
    return norm / 49


def Qq(x):
    x = sp.Rational(x)
    return Q(int(x.p), int(x.q))


def terms(d):
    return [(i, j) for j in range(d // 2 + 1) for i in range(d - 2 * j + 1)]


basis = [(i, j) for j in range(3) for i in range(5)]
cols = terms(14)
pos = {m: i for i, m in enumerate(cols)}
multipliers = [terms(9), [(i, j) for i, j in terms(8) if i < 5], basis]


def dense(polynomials):
    out = []
    for poly, rows in zip(polynomials, multipliers, strict=True):
        entries = [
            (i, j, Poly([Qq(w) for w in reversed(sp.Poly(v, l).all_coeffs())]))
            for (i, j), v in sp.Poly(poly, a, s).terms()
        ]
        for r, d in rows:
            row = [Poly() for _ in cols]
            for i, j, v in entries:
                row[pos[i + r, j + d]] = v
            out.append(row)
    assert len(out) == len(cols) == 64
    return out


def evaldet(matrix, val):
    return Matrix([[p(val) for p in row] for row in matrix]).det()


def normalizer():
    f = 56 * a**5 + 8 * a**3 * s - 6 * a * s**2
    g = 280 * a**6 + 36 * a**4 * s - 18 * a**2 * s**2 - 7 * s**3
    M = dense([f, g, sp.S.One])
    d = evaldet(M, 0)
    assert d
    return d


def interpolate(values):
    # Lagrange combination at consecutive integer nodes.
    x = Poly([0, 1])
    p = Poly([1])
    for i in range(len(values)):
        p *= x - i
    q = p.derivative()
    res = Poly()
    for i, v in enumerate(values):
        res += (p // (x - i)) * (v / q(i))
    return res


def norm(forms, normal):
    M = dense(forms)
    pol = interpolate([evaldet(M, i) / normal for i in range(196)])
    assert all(evaldet(M, i) == normal * pol(i) for i in [-4, 203])
    return pol


def sturm(R):
    P = R // R.gcd(R.derivative())
    p, q = P, P.derivative()
    at = [0, 0]
    prev = [0, 0]
    while p:
        b = 1 if p.leading_coefficient() > 0 else -1
        for i, u in enumerate((b * (-1) ** p.degree(), b)):
            at[i] += int(prev[i] * u < 0)
            prev[i] = u
        if not q:
            break
        rem = -(p % q)
        if rem:
            rem /= abs(rem.leading_coefficient())
        p, q = q, rem
    assert p.degree() == 0
    return at[0] - at[1]


def zero_family(line, b, r, raw_forms):
    assert line[6].diff(s) == c[2] / 2
    # If there is a full branch then a=0 and l=-(k+p*s)/h.
    X = sp.Symbol("X")
    U = sp.Symbol("U")
    ell = -X / h
    y11 = 3 * X**2 / (4 * h) + U
    y12 = X**3 / h**2
    y13 = ((c[2] / (4 * h) + 8 * U / h**2) * X**2 - c[2] * U) / 2
    for row in raw_forms:
        assert not sp.cancel(
            row.subs(a, 0).xreplace({l: ell, k: X, b0: y11, r0: y12, d0: y13})
        )
    T = sp.Symbol("T")
    Pval = 7 * T**2 / 2
    Hval = Pval * T
    Tval = c[2]
    v7 = c[3] / 2 - Pval**2 / (4 * Hval)
    v8 = c[4] / 2 - c[2] ** 2 / 8 - k * Pval**2 / Hval**2
    v2 = sp.Rational(3, 2) * (Tval * v7 - Tval * c[3] + c[5])
    Bstar = Hval**2 * v2 / (4 * Pval**2) - Tval * Hval / 32
    sub = {p: Pval, h: Hval, d7: v7, d8: v8}
    assert not sp.cancel(b.subs(sub) - 3 * Pval**2 / (4 * Hval))
    assert not sp.cancel(r.subs(sub) - 3 * k * Pval**2 / Hval**2)
    for poly, i in [(y11, 11), (y12, 12), (y13, 13)]:
        desired = poly.subs({X: k + Pval * s, h: Hval, U: Bstar})
        for j in range(2, 4):
            assert not sp.expand(sp.cancel(line[i].subs(sub) - desired)).coeff(s, j)
    print("All nine free parameters of the zero-norm family verified")


def scalar_modular_unit(v, pr):
    return int(v.p) % pr != 0 and int(v.q) % pr != 0


def distinct_s(forms):
    # At each simple zero of the determinant the right kernel is generated
    # by monomial evaluation. Two fixed cofactors recover the s value.
    pr = 65521
    assert sp.isprime(pr) and scalar_modular_unit(normalizer(), pr)
    x = nmod_poly([0, 1], pr)

    def scalar_mod(v):
        return (int(v.p) * pow(int(v.q), -1, pr)) % pr

    M = [
        [nmod_poly([scalar_mod(v) for v in poly.coeffs()], pr) for poly in row]
        for row in dense(forms)
    ]
    n = 196

    def point(i):
        return nmod_mat([[int(v(i)) for v in row] for row in M], pr)

    nodes = []
    k = 0
    while len(nodes) < n:
        A = point(k)
        D = A.det()
        if D:
            U = A.inv()
            nodes.append((k, int(D), int(D * U[0, 49]), int(D * U[pos[0, 1], 49])))
        k += 1
        assert k < 300
    T = nmod_poly([1], pr)
    for k, *_ in nodes:
        T *= x - k
    y = [nmod_poly([], pr) for _ in range(3)]
    for k, *coords in nodes:
        Z = (T // (x - k)) * pow(int(T.derivative()(k)), -1, pr)
        for j, v in enumerate(coords):
            y[j] += Z * v
    D, A, B = y
    print("norm/cofactor degrees", D.degree(), A.degree(), B.degree())
    assert D.degree() == 168 and D.gcd(D.derivative()).is_one()
    assert A.degree() <= 182 and B.degree() <= 186
    E, U, _ = A.xgcd(D)
    print("denominator gcd degree", E.degree())
    assert E.is_one()
    svalue = (B * U) % D
    columns = []
    for _ in range(168):
        columns.append([int(svalue[i]) for i in range(168)])
        svalue = svalue.left_shift(1) % D
    cp = nmod_mat(columns, pr).charpoly()
    print("repetition gcd degree", cp.gcd(cp.derivative()).degree())
    assert cp.degree() == 168 and cp.gcd(cp.derivative()).is_one()
    print("All 168 s coordinates are distinct modulo", pr)


def check_sample(
    raw,
    selected,
    params,
    normal,
    K,
    scalar_data,
    expected_degree,
    repeated=None,
    num=None,
    kind=None,
):
    scalar_params, scalar_values = scalar_data
    hx, px, bx, kx, qx, rx = params
    special = (hx, px, bx, kx, qx, rx)
    src = [p.xreplace(selected) for p in raw]
    R = norm(src, normal)
    assert R.degree() == expected_degree
    vals = [
        Qq(z0.xreplace(dict(zip(scalar_params, special, strict=True))))
        for z0 in scalar_values
    ]
    assert R[168] == Qq(K) * vals[0] and R[167] == Qq(K) * vals[1]
    if expected_degree < 0:
        assert px
        assert all(not sp.expand(f.subs({a: 0, s: -(kx + hx * l) / px})) for f in src)
        print("Identically zero determinant and full affine branch")
        return
    if kind == "odd":
        assert vals == [0, 14406]
        print("Degree 167, leading scalar test", vals)
        return
    rr = R.gcd(R.derivative())
    assert rr == Poly([0, 1]) ** repeated
    cnt = sturm(R)
    assert cnt == num
    if kind == "simple":
        assert R(-15) * R(-14) < 0 and R(Q(-1, 10)) * R(0) < 0
        print("Exactly two real roots, in (-15,-14) and (-1/10,0)")
        distinct_s(src)
        return
    special = [f.subs(l, 0) for f in src]
    Gz = sp.groebner(special, a, s, domain=sp.QQ)
    checks = (
        [a - s, s**2 + 1]
        if kind == "conjugate"
        else [8 * a * a - s * s, a * s * s, s**3]
    )
    assert all(not Gz.reduce(f)[1] for f in checks)
    assert all(
        not sp.groebner(checks, a, s, domain=sp.QQ).reduce(f)[1] for f in special
    )
    print(
        "Degree",
        expected_degree,
        "distinct real l",
        cnt,
        "multiplicity at zero",
        repeated + 1,
        "real triples over zero",
        0 if kind == "conjugate" else 1,
    )
    if kind == "conjugate":
        assert (
            sp.Matrix(src).jacobian([a, s, l]).subs({l: 0, a: sp.I, s: sp.I}).det() != 0
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    raw_forms = get_chart()
    line, b, r = labels()
    raw = [sp.expand(f.xreplace(dict(zip(c, line, strict=True)))) for f in raw_forms]
    scalar_data = scalar()
    K = faces(raw, b, r)
    print("Universal positive factor", K)
    zero_family(line, b, r, raw_forms)
    normal = normalizer()
    print("64 by 64 reference determinant", normal)
    simple = draw_parameters(
        [12, 4, 54, 40, 114, 144, 117, 224, 4, 132, -343, -160],
        [0, 0, 4, 0, 42, 12, 166, 102, 310, 318, 240, 450],
    )
    conjugate = draw_parameters(
        [8, 4, 28, 32, 62, 108, 118, 208, 308, 276, 389, 830],
        [0, 0, 4, 0, 28, 12, 84, 84, 252, 240, 1294, 982],
    )
    examples = [
        (
            data(
                {c[3]: 1, c[5]: 1, h: sp.Rational(7, 4), d7: sp.Rational(31, 48), q: 1}
            ),
            167,
            None,
            None,
            "odd",
        ),
        (data({c[3]: 1, c[5]: 1, h: 1}), 168, 5, 7, "multiple"),
        (simple, 168, 0, 2, "simple"),
        (
            data(
                {
                    c[3]: 1,
                    c[5]: 1,
                    h: 28,
                    b0: sp.Rational(3, 2),
                    d7: sp.Rational(-5, 4),
                    p: 14,
                }
            ),
            -1,
            None,
            None,
            "zero",
        ),
        (conjugate, 168, 1, 13, "conjugate"),
    ]
    for selected, degree, rep, count, kind in examples:
        tags = [e.xreplace(selected) for e in [h, p, b, k, q, r]]
        check_sample(
            raw, selected, tags, normal, K, scalar_data, degree, rep, count, kind
        )
    print("PASS")
