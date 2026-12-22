"""Exact audit of the five-line and arbitrary-lower-coefficient statements at degree 32.

Usage: python -B audit_vertical32.py /path/to/open-math-lean-studies
Requires python-flint, SymPy and git with the pinned tree present.
"""

import functools
import itertools
import math
import subprocess
import sys
import tempfile
from pathlib import Path

import sympy as sp
from flint import fmpq, fmpq_mpoly_ctx, nmod_mat, nmod_poly
from flint import fmpq_poly as P

PIN = "ebd7f53001554bc0566b20fc881f3adabeaf2797"
a, l = sp.symbols("a l")
c = sp.symbols("c0:14")
h, k, b, r, d = c[9:14]


def raw_rows():
    repo = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent
    folder = "MultiplicationBudget/degree32/a_exchange/boundary_chart"
    # Load only the original seven equations, no later endpoint or chart code.
    with tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parent) as tmp:
        for name in ["model.py", "polynomial.py"]:
            data = subprocess.check_output(
                ["git", "cat-file", "blob", f"{PIN}:{folder}/{name}"], cwd=repo
            )
            (Path(tmp) / name).write_bytes(data)
        sys.path.insert(0, tmp)
        try:
            from model import forms

            rows, names = forms(False, True)
        finally:
            sys.path.pop(0)
    assert names[:7] == ("K", "u", "w", "l", "g", "b", "a")
    ctx = rows[0].context()
    v = ctx.gens()
    rows[3] -= 2 * (v[5] * rows[1] + v[6] * rows[2])
    return rows


def get_chart():
    # Rebuild the singular germ by rho-adic recurrence with raw S slots and R=0.
    rows = raw_rows()
    ring = fmpq_mpoly_ctx.get(("A", "L", *[f"s{i}" for i in range(3, 15)]))
    A, L, *slots = ring.gens()
    zero, one = ring.constant(0), ring.constant(1)
    coeffs = []
    for raw, powk in zip(rows, (2, 3, 3, 3, 5, 5, 5), strict=True):
        chunk = {}
        for mm, q in raw.to_dict().items():
            if any(mm[22:]):
                continue
            # Physical substitutions K^e U^i W^j G^k, b=1, A rho^2, L rho.
            power = sum(mm[:5]) + mm[4] - powk
            assert power >= 0
            height = mm[3] + 2 * mm[6] + sum((23 - i) * mm[i] for i in range(7, 22))
            if height > 13:
                continue
            assert not any(mm[7:10])
            key = height, mm[1], mm[2], mm[4], power
            idx = mm[6], mm[3], *mm[10:22]
            group = chunk.setdefault(key, {})
            group[idx] = group.get(idx, 0) + q
        coeffs.append([(key, ring.from_dict(vals)) for key, vals in chunk.items()])

    y = [[zero for _ in range(14)] for _ in range(4)]
    y[0][0] = -one

    @functools.cache
    def evaluate(m, n):
        if n < 0:
            return zero
        if sum(m) == 0:
            return one if n == 0 else zero
        if sum(m) == 1:
            return y[m.index(1)][n]
        # Balance the number of factors when multiplying truncated series.
        left = [0] * 4
        for _ in range(sum(m) // 2):
            chosen = max(range(4), key=lambda i: m[i] - left[i])
            left[chosen] += 1
        right = tuple(i - j for i, j in zip(m, left, strict=True))
        return sum(
            (evaluate(tuple(left), t) * evaluate(right, n - t) for t in range(n + 1)),
            zero,
        )

    def coeff(i, n):
        return sum(
            (p * evaluate(key[1:], n - key[0]) for key, p in coeffs[i] if key[0] <= n),
            zero,
        )

    def tangent(i, j):
        return sum(
            (
                p
                * key[1 + j]
                * evaluate(tuple(k - int(q == j) for q, k in enumerate(key[1:])), 0)
                for key, p in coeffs[i]
                if key[0] == 0 and key[1 + j]
            ),
            zero,
        )

    M = sp.Matrix(4, 4, lambda i, j: sp.Rational(str(tangent(i, j))))
    assert M.det() == -8
    inv = -M.inv()
    for n in range(1, 14):
        R = [coeff(i, n) for i in range(4)]
        for i in range(4):
            y[i][n] = sum(
                (int(inv[i, j].p) * R[j] / int(inv[i, j].q) for j in range(4)), zero
            )
        evaluate.cache_clear()
    orders = {}
    for i in range(7):
        for n in range(14):
            val = coeff(i, n)
            if val:
                orders[i, n] = val
    assert set(orders) == {(4, 10), (4, 13), (5, 10), (5, 13), (6, 12)}
    assert orders[5, 10] == -2 * orders[4, 10]
    assert [j for j in range(14) if y[3][j]] == [11]
    P, Q, D, B = (
        orders[4, 10],
        y[3][11],
        orders[6, 12],
        orders[5, 13] + 2 * orders[4, 13],
    )
    assert [
        p.derivative(i) for p, i in zip([P, Q, D, B], [5, 4, 3, 2], strict=True)
    ] == [-2, 1, 2, 2]
    print(
        "Raw seven-row recurrence, tangent determinant",
        M.det(),
        "and four pivots verified",
    )
    # Introduce c coordinates only after extracting the four rho coefficients.
    C = [one, zero] + slots
    Snew = [None] * 3 + [
        sum((C[j] * C[16 - i - j] for j in range(17 - i)), zero) for i in range(3, 15)
    ]
    args = [A + C[2] / 2, L, *Snew[3:]]

    def convert(poly):
        x = poly.compose(*args)
        return sp.expand(
            sum(
                sp.Rational(str(coef))
                * sp.prod(t**e for t, e in zip((a, l, *c[2:]), idx, strict=True))
                for idx, coef in x.to_dict().items()
            )
        )

    pp, qq, dd, bb = [convert(x) for x in (P, Q, D, B)]
    assert sp.diff(qq, b) == 2
    assert sp.diff(pp, k) == -4 and sp.diff(dd, r) == 4 and sp.diff(bb, d) == 4
    # Triangular inversion in c, avoiding the S-translation routine of the original script.
    F = sp.expand(pp / 2)
    G = sp.expand(-(dd.xreplace({k: k + F / 2})) / 2)
    J = sp.expand(-(bb.xreplace({k: k + F / 2, r: r + G / 2})) / 2)
    print("Raw to quartic translation", *[len(sp.Add.make_args(v)) for v in (F, G, J)])
    return F, G, J


def polys(F, G, J):
    # Independent construction of F,G from Phi and integration.
    phi = 4 * (l**8 + sum(c[i] * (-l) ** (8 - i) for i in range(2, 9)))
    F0 = sp.expand(
        -2 * k
        - 2 * h * l
        + sum(
            phi.diff(l, 2 * j)
            * a ** (j + 1)
            / (math.factorial(j) * math.factorial(j + 1))
            for j in range(5)
        )
    )
    assert F == F0
    G0 = sp.expand(
        -2 * r
        - 2 * h * l**3
        + sp.integrate((6 * a + 3 * l * l) * F0.diff(a) + 6 * l * F0.diff(l), a)
    )
    assert G == G0
    assert (
        sp.expand(G.diff(l) - (6 * a + 3 * l * l) * F.diff(l) - 6 * l * a * F.diff(a))
        == 0
    )
    assert sp.expand(F.diff(l, 2) - a * F.diff(a, 2)) == 0
    assert (
        sp.expand(
            F.diff(a) * G.diff(l)
            - F.diff(l) * G.diff(a)
            - 6 * l * (a * F.diff(a) ** 2 - F.diff(l) ** 2)
        )
        == 0
    )
    assert (
        sp.expand(
            J.subs(a, 0)
            + 6 * h * l**4
            - c[2] * h * l**2
            - (8 * l * l - c[2]) * b
            + 2 * d
        )
        == 0
    )
    assert J.diff(b) == 8 * l * l - 6 * a - c[2] and J.diff(d) == -2
    # Homogeneous weights of every monomial in the three rows.
    weights = [2, 1, *range(2, 14)]
    for poly, target in zip([F, G, J], [10, 12, 13], strict=True):
        for monom in sp.Poly(poly, a, l, *c[2:]).monoms():
            assert sum(i * j for i, j in zip(monom, weights, strict=True)) == target
    assert all(not F.diff(v) and not G.diff(v) for v in [b, d])
    print("Integrated F and G, PDE, Jacobian and all raw monomial weights verified")


def bracket(poly, signs, probes):
    # Rational interval arithmetic on all roots, using a degree bound to prove exhaustion.
    def interval(pol, x, y):
        lo = hi = 0
        for coeff in sp.Poly(pol, a).all_coeffs():
            products = [x * lo, x * hi, y * lo, y * hi]
            lo = min(products) + coeff
            hi = max(products) + coeff
        assert lo > 0 or hi < 0
        return sp.sign(lo)

    ivs = sp.Poly(poly, a).intervals(eps=sp.Rational(1, 10**10))
    assert len(ivs) == sp.degree(poly, a)
    assert all(n == 1 and y < 0 for (x, y), n in ivs)
    for ((x, y), _), row in zip(ivs, signs, strict=True):
        for val, probe in zip(row, probes, strict=True):
            assert interval(probe, x, y) == val
    return ivs


def asymptotics(F, G, J):
    f, g, j = [v.subs(l, 1).xreplace({w: 0 for w in c}) for v in [F, G, J]]
    bracket(
        sp.cancel(f / a),
        [(1, -1, -1), (-1, 1, 1), (1, -1, -1), (-1, 1, -1)],
        [f.diff(a), g, j],
    )
    gs = sp.cancel(g / a)
    bracket(
        gs,
        [(-1, -1, -1), (1, 1, 1), (-1, -1, -1), (1, 1, 1), (-1, -1, -1)],
        [g.diff(a), j, f],
    )
    # Separating the 50 finite scaled points with their weighted slopes.
    t = sp.Symbol("t")
    for target in [2 - t * f, 2 * (4 - 3 * a) ** 5 - t * f]:
        disc = sp.Poly(sp.resultant(gs, target, a), t)
        assert disc.degree() == 5 and disc.gcd(disc.diff()).degree() == 0
    for idx in (3, 5, 7, 9):
        fj, gj = [v.diff(c[idx]).subs(l, 1) for v in (F, G)]
        z = 4 - 3 * a
        L = (15 * f + z * f.diff(a)) * gj - z * fj * g.diff(a)
        assert sp.degree(sp.gcd(gs, L), a) == 0
    print("Five angular roots and both separations, with odd orders 3,5,7,9")
    # Independent endpoint limits in the k -> positive infinity experiment.
    A, L = sp.symbols("A L")
    for v, w, expected in zip(
        [F, G],
        [1, 3],
        [4 * A * L**8 - 2 - 2 * h * L, 12 * A * L**10 - 2 * h * L**3],
        strict=True,
    ):
        y = sp.Poly(sp.expand(v.xreplace({a: A * t**7, l: L / t, k: 1 / t}) * t**w), t)
        assert y.nth(0) == expected


def endpoint_audit(F, G, J):
    t, z, p, q, v, w, s = sp.symbols("t z p q v w s")

    def face(f, i, n, d, expected, eps=1):
        # Direct Laurent substitution. The absence of negative t exponents
        # is separately tested by converting to a univariate polynomial.
        y = sp.Poly(sp.expand(f.xreplace({a: z / t**i, l: eps / t**n}) * t**d), t)
        assert not sp.expand(y.nth(0) - expected)

    m = q * (8 * l**2 - 6 * a - c[2]) - 2 * w
    for f, deg, want in zip(
        [F, G, J],
        [1, 3, 4],
        [4 * z - 2 * h, 12 * z - 2 * h, 16 * z - 6 * h],
        strict=True,
    ):
        face(f, -7, 1, deg, want)
    face(G - v * F, -7, 1, 3, 12 * z - 2 * h)
    face(J + m * F / 2, -7, 1, 4, 16 * z - 6 * h)
    face(J + m * G / 2, -7, 1, 5, 4 * q * (12 * z - 2 * h))
    face(J - w * G, -7, 1, 4, 16 * z - 6 * h)
    # Infer all three slopes by the line itself.
    point = {c[8]: c[8] + s, k: k + p * s, b: b + q * s, r: r + v * s, d: d + w * s}
    A, B, C = [sp.cancel((f.xreplace(point) - f) / s) for f in [F, G, J]]
    assert not any(f.has(s) for f in [A, B, C])
    assert (
        sp.expand(A - 4 * a + 2 * p) == 0
        and sp.expand(B - 12 * a * (l * l + a) + 2 * v) == 0
    )
    assert not sp.expand(C - 4 * a * (4 * l**3 - 18 * a * l - c[2] * l) - m)
    D, T, V = [sp.expand(f) for f in (A * G - B * F, A * J - C * F, B * J - C * G)]
    assert sp.Poly(D, a).LC() == 448
    assert sp.expand(B.subs(a, p / 2)) == 6 * l**2 * p + 3 * p**2 - 2 * v
    D0 = 32 * a**3 * (14 * a**4 + 294 * a**3 + 525 * a**2 + 182 * a + 12)
    T0 = -128 * a**3 * (126 * a**4 + 427 * a**3 + 280 * a**2 + 49 * a + 2)
    bracket(
        sp.cancel(D0 / a**3), [(1, 1), (-1, -1), (1, 1), (-1, -1)], [D0.diff(a), T0]
    )
    face(D, 2, 1, 14, D0.subs(a, z))
    face(T, 2, 1, 15, T0.subs(a, z))
    face(D, 1, 1, 11, -24 * z * (p - 16 * z * z))
    face(T, 1, 1, 12, -32 * z * (p + 8 * z * z))
    face(D, -7, 1, 3, -4 * p * (6 * z - h))
    face(T, -7, 1, 4, -4 * p * (8 * z - 3 * h))
    D, T, V = [f.subs(p, 0) for f in (D, T, V)]
    face(D, 0, 1, 8, 8 * z * (48 * z * z + v))
    face(T, 0, 1, 10, -32 * z * q)
    face(T.subs(q, 0), 0, 1, 9, -256 * z**3)
    face(D, -7, 1, 1, 4 * v * (2 * z - h))
    face(V, -7, 1, 5, -16 * q * (6 * z - h))
    face(V.subs(q, 0), -7, 1, 4, -4 * v * (8 * z - 3 * h))
    D, T = D.subs(v, 0), T.subs(v, 0)
    for eta in (-1, 1):
        face(D, -5, 2, 1, 16 * z * (24 * z * z + eta * h), eta)
        face(T, -5, 2, 15, -32 * z * q, eta)
        face(T.subs(q, 0), -5, 2, 11, 8 * z * w, eta)
        face(T.subs({q: 0, w: 0}), -5, 2, 3, -8 * z * (32 * eta * z * z - h), eta)
    H = sp.cancel(D / (4 * a))
    assert not sp.expand(H - G + 3 * (l * l + a) * F)
    assert not sp.expand(H.subs(a, 0) - (4 * h * l**3 + 6 * k * l * l - 2 * r))
    assert not sp.expand((H.diff(l) + 6 * l * F).subs(a, 0))
    assert not sp.expand((H.diff(a) + 12 * h * l + 3 * F).subs(a, 0))
    assert (
        sp.expand(sp.hessian(H, (a, l)).det().subs({a: 0, l: 0, r: 0, k: 0}))
        == -36 * h**2
    )
    print("All finite-jump data and Laurent endpoint substitutions verified")


# Arithmetic on QQ[l]. Compute the norm from the quotient basis of F, then a
# coordinate of the inverse from an adjugate row. No bivariate resultant for
# either explicit instance.


def rational(v):
    v = sp.Rational(v)
    return fmpq(int(v.p), int(v.q))


def det(matrix):
    ans = P()
    for perm in itertools.permutations(range(len(matrix))):
        neg = sum(i > j for idx, i in enumerate(perm) for j in perm[idx + 1 :]) % 2
        term = P([1])
        for i, jj in enumerate(perm):
            term *= matrix[i][jj]
        ans += -term if neg else term
    return ans


def multG(F, G):
    def split(x):
        ans = []
        poly = sp.Poly(x, a)
        for i in range(poly.degree() + 1):
            temp = sp.Poly(poly.nth(i), l)
            ans.append(P([rational(v) for v in reversed(temp.all_coeffs())]))
        return ans

    f, g = map(split, (F, G))
    assert len(f) == 6 and f[5] == 56

    def reduce(v):
        while len(v) > 5:
            z = v.pop() / 56
            for i in range(5):
                v[len(v) - 5 + i] -= z * f[i]
        return v

    cols = [reduce(g)]
    for _ in range(4):
        cols.append(reduce([P()] + cols[-1]))
    return [[col[i] for col in cols] for i in range(5)]


def sturm(x):
    assert x.degree() == 51
    counts = [0, 0]
    signs = [0, 0]
    y = x.derivative()
    while x:
        sign = 1 if x.leading_coefficient() > 0 else -1
        for j, s in enumerate([sign * (-1) ** x.degree(), sign]):
            counts[j] += int(signs[j] * s < 0)
            signs[j] = s
        if not y:
            assert x.degree() == 0
            break
        rem = -(x % y)
        if rem:
            rem = rem / abs(rem.leading_coefficient())
        x, y = y, rem
    assert counts[0] - counts[1] == 5
    print(
        "Norm degree 51, squarefree, Sturm variations", counts, "giving 5 real points"
    )


def mod(v, p):
    if isinstance(v, P):
        return nmod_poly([mod(w, p) for w in v], p)
    z = rational(v) if not isinstance(v, fmpq) else v
    return int(z.p) * pow(int(z.q), -1, p) % p


def gcdinv(v, q):
    g, w, _ = v.xgcd(q)
    assert g.is_one()
    return w


def test_norm(F, G, J, roots=None):
    mat = multG(F, G)
    N = det(mat)
    sturm(N)
    # Left-kernel ratio recovers the a coordinate at all roots at once.
    cofactors = []
    for i in (0, 1):
        minor = [
            [v for j, v in enumerate(row) if j != 0]
            for ii, row in enumerate(mat)
            if ii != i
        ]
        cofactors.append((-1) ** i * det(minor))
    p = 1000003
    assert sp.isprime(p)
    n = mod(N, p)
    assert n.degree() == 51 and n.gcd(n.derivative()).is_one()
    ll = nmod_poly([0, 1], p)
    aa = (mod(cofactors[1], p) * gcdinv(mod(cofactors[0], p), n)) % n

    def ev(Q):
        y = nmod_poly([], p)
        for (i, j), v in sp.Poly(Q, a, l).terms():
            y += mod(v, p) * aa**i * ll**j
        return y % n

    assert not ev(F) and not ev(G)
    if roots is None:
        mark = (4 * ll * ll - 3 * aa) % n
    else:
        for t in roots:
            assert not N(rational(t))
            z = ll - mod(t, p)
            assert not n % z
            n = n // z
        assert n.degree() == 46
        mark = (-ev(J.subs(b, 0)) * gcdinv(ev(J.diff(b)), n)) % n
    # The element separates the geometric points if its multiplication
    # characteristic polynomial is squarefree.
    cols = []
    w = mark
    for _ in range(n.degree()):
        cols.append([int(w[i]) for i in range(n.degree())])
        w = (w * ll) % n
    cp = nmod_mat(cols, p).charpoly()
    assert cp.degree() == n.degree() and cp.gcd(cp.derivative()).is_one()
    print(
        "At p =",
        p,
        "the multiplication characteristic polynomial has",
        cp.degree(),
        "distinct geometric roots",
    )


def examples(F, G, J):
    m = sp.Symbol("m")
    slope = (4 * l**2 - m) / 3
    PK = sp.Poly(F.subs(a, slope) + 2 * k, l)
    QK = sp.Poly(G.subs(a, slope) + 2 * r, l)
    assert (PK.degree(), QK.degree()) == (10, 12)
    assert PK.nth(9) == 0
    for j, expect in zip(
        (3, 5, 7, 9),
        (-sp.Rational(4624, 27), -sp.Rational(80, 3), -sp.Rational(16, 3), -2),
        strict=True,
    ):
        val = PK.nth(10 - j).xreplace({c[i]: 0 for i in range(3, j, 2)})
        assert sp.expand(val - expect * c[j]) == 0
    print("Slope sections have full degrees and four triangular odd pivots")
    sharp = {w: 0 for w in c}
    sharp.update({h: -1, k: 1, r: 1})
    test_norm(*(p.xreplace(sharp) for p in (F, G, J)))
    variables = (*c[2:11], c[12])
    roots = [sp.Rational(z, 10) for z in [-5, -2, 1, 4, 9]]
    points = [{a: (4 * z * z - 4) / 3, l: z} for z in roots]
    eqs = [poly.xreplace(pt) for poly in [F, G] for pt in points]
    sol = sp.linsolve(eqs, variables)
    assert len(sol) == 1
    data = dict(zip(variables, next(iter(sol)), strict=True))
    assert all(x.is_Rational for x in data.values())
    assert data[h] < 0 and data[c[3]] != 0 and data[c[2]] * data[c[3]] != 2 * data[c[5]]
    f, g, j = [
        sp.expand(v.subs(d, (4 - c[2] / 2) * b).xreplace(data)) for v in (F, G, J)
    ]
    p1, p2 = [sp.Poly(v.subs(a, slope.subs(m, 4)), l) for v in (f, g)]
    assert p1.gcd(p2).monic() == sp.Poly(sp.prod(l - z for z in roots), l)
    vals = [j.xreplace(row) for row in points]
    assert all(w.is_Rational and w for w in vals)
    assert len(set(vals)) == 5
    assert all(not w.is_integer for w in vals)
    assert [int(sp.floor(u)) for u in vals] == [-9, -2, -32, -18, 34]
    print(
        "Forced parallel lines. Five distinct nonzero offsets with signs",
        *[sp.sign(w) for w in vals],
    )
    test_norm(f, g, j, roots)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    F, G, J = get_chart()
    polys(F, G, J)
    asymptotics(F, G, J)
    endpoint_audit(F, G, J)
    examples(F, G, J)
