"""Loss-four lines at degree 32 with vanishing quadratic coefficient.
Run python -B loss_four_critical32.py in a git checkout with the pinned graph.
The optional --line takes two lists of 12 rational entries in descending order,
starting at Y30 and V30. Quote nonintegral rationals, for example "17/3".
"""

import argparse
import itertools
import json
from pathlib import Path

import sympy as sp
from flint import fmpq as Q
from flint import fmpq_mat as Mat
from flint import fmpq_poly as Poly

import plane_losses32_audit as A

HERE = Path(__file__).resolve().parent
BASIS = [(i, j) for i in range(5) for j in range(3)]
INDEX = {m: i for i, m in enumerate(BASIS)}
Z = Poly()
UNIT = Poly([1])


def data(forms):
    # Indices on Y and V denote the degree loss in this module.
    vel = [A.zero] * 4 + [4 * A.one, A.zero, 7 * A.Y[2] / 2, *A.V[7:]]
    base = A.raw(vel)
    assert base[9].degrees()[2] <= 1
    vel[9] -= 4 * A.at(base[9], 1)
    co = A.raw(vel)
    assert co[9].degrees()[2] == 0 and co[10].degrees()[2] == 1
    raw = A.mapped(forms, co)
    h = co[9]
    k, p = A.at(co[10], 0), A.at(co[10], 1)
    q, b = A.at(co[11], 1), A.at(co[11], 2)
    r = A.at(co[12], 2)
    assert r == 3 * A.at(co[4], 0) / 2 - 3 * A.at(co[8], 1) - 3 * co[2] ** 2 / 8
    s = A.ss
    assert b == 3 * co[3] / 2 - 3 * A.at(co[7], 1)
    # Extract the first two powers of 1/l in a=z l^-7, s=u l.
    inner = []
    for row, degree in zip(raw, (1, 3, 4), strict=True):
        items = [{}, {}]
        for m, c in row.terms():
            offset = int(degree + 7 * m[0] - m[1] - m[2])
            assert offset >= 0
            if offset < 2:
                key = (m[0], 0, *m[2:])
                items[offset][key] = c
        inner.append([A.A.from_dict(d) for d in items])
    assert inner == [
        [4 * A.aa - 2 * h - 2 * p * s, -2 * k],
        [12 * A.aa - 2 * h - 7 * s**3, -2 * r * s**2],
        [16 * A.aa - 6 * h + 8 * b * s**2, 8 * q * s],
    ]
    # The twelve nonzero outer roots have no first-order correction.
    for row, weight in zip(raw, (10, 12, 13), strict=True):
        assert all(2 * m[0] + m[1] + 4 * m[2] != weight - 1 for m in row.monoms())
    print("All six inner coefficients and the missing first outer correction checked")
    return raw, vel, (h, p, b, k, q, r)


def scalar_resultant():
    u, h, p, b, k, q, r, t = sp.symbols("u h p b k q r t")
    C = 4 * h + 6 * p * u - 7 * u**3
    B = 2 * h + 8 * p * u + 8 * b * u**2
    Ct = 6 * k - 2 * r * u**2
    Bt = 8 * k + 8 * q * u
    expr = sp.Poly(sp.resultant(C + Ct * t, B + Bt * t, u), t)
    delta = (
        49 * h**2 + 1024 * b**3 * h - 960 * b**2 * p**2 - 1008 * b * h * p + 1120 * p**3
    )
    assert sp.expand(expr.nth(0) - 8 * h * delta) == 0
    # A common root with h != 0 is nonzero. Recover h and b from it.
    hu = (7 * u**3 - 6 * p * u) / 4
    bu = -(7 * u**2 + 10 * p) / (16 * u)
    assert sp.cancel(B.subs({h: hu, b: bu})) == 0
    assert sp.cancel(B.diff(u).subs(b, bu) + 7 * u**2 + 2 * p) == 0
    print("Inner resultant constant and common-root formulas checked")
    return sp.lambdify([h, p, b, k, q, r], (expr.nth(0), expr.nth(1)), "sympy")


def weight(m):
    return m[0] + 2 * m[1]


def layer(n):
    return [(n - 2 * j, j) for j in range(n // 2 + 1)]


def add(m, n):
    return m[0] + n[0], m[1] + n[1]


def blocks():
    tops = (
        {(5, 0): 56, (3, 1): 8, (1, 2): -6},
        {(6, 0): 280, (4, 1): 36, (2, 2): -18, (0, 3): -7},
    )
    records = []
    for h in range(5, 17):
        rows = [(0, m) for m in layer(h - 5)] + [
            (1, m) for m in layer(h - 6) if m[0] < 5
        ]
        cols = [m for m in layer(h) if m not in INDEX]
        M = Mat(
            [[tops[k].get((i - u, j - v), 0) for i, j in cols] for k, (u, v) in rows]
        )
        assert M.nrows() == M.ncols() and M.det()
        records.append((rows, cols, M.inv().tolist()))
    print("All twelve rational leading blocks are invertible")
    return records


def matrix_data(forms, special):
    def convert(p):
        out = {}
        for m, x in p.subs(special).terms():
            i, r, j, *flags = map(int, m)
            assert not any(flags)
            coef = out.setdefault((i, j), Poly())
            coef[r] = x
        return out

    return [convert(p) for p in forms]


def reduction(forms, records):
    table = {m: [Poly([int(m == n)]) for n in BASIS] for m in BASIS}
    assert [max(map(weight, p)) for p in forms] == [5, 6, 6]

    def reduce(terms):
        target = [Poly() for _ in BASIS]
        for m, b in terms:
            for i, q in enumerate(table[m]):
                if q:
                    target[i] += b * q
        return target

    for rows, cols, inv in records:
        rhs = [
            reduce(
                (add(m, n), -b) for n, b in forms[k].items() if add(m, n) not in cols
            )
            for k, m in rows
        ]
        for m, row in zip(cols, inv, strict=True):
            table[m] = [
                sum((a * x for a, x in zip(row, terms, strict=True) if a and x), Poly())
                for terms in zip(*rhs, strict=True)
            ]

    def multiply(p):
        return [reduce((add(m, n), b) for n, b in p.items()) for m in BASIS]

    assert all(not v for p in forms[:2] for row in multiply(p) for v in row)
    return table, multiply(forms[2])


def determinant(matrix):
    # Fraction-free elimination. Every division is checked exactly.
    M = [row.copy() for row in matrix]
    n = len(M)
    denom = UNIT
    sign = 1
    for k in range(n - 1):
        if not M[k][k]:
            pos = next((i for i in range(k + 1, n) if M[i][k]), None)
            if pos is None:
                return Poly()
            M[k], M[pos] = M[pos], M[k]
            sign = -sign
        pivot = M[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j], r = divmod(pivot * M[i][j] - M[i][k] * M[k][j], denom)
                assert not r
        denom = pivot
    return sign * M[-1][-1]


def fixed(raw, vel, cb, base, direction):
    assert len(base) == len(direction) == 12
    assert not any(direction[:2]) and direction[2] and not direction[3]
    direction = [4 * d / direction[2] for d in direction]
    vals = {i + 3: x for i, x in enumerate(base + direction)}
    const = lambda p: p.subs(vals).to_dict().get((0,) * 27, Q(0))
    assert all(const(p) == x for p, x in zip(vel[2:], direction, strict=True))
    labels = tuple(const(p) for p in cb)
    assert labels[0]
    return matrix_data(raw, vals), labels


def example(t0, tt):
    # Return ordinary coordinates from C and its tangent, since A=C^4.
    def conv(a, b):
        return [sum((a[i] * b[k - i] for i in range(k + 1)), Q(0)) for k in range(14)]

    c = [Q(1), Q(0)] + [Q(t0.get(i, 0)) for i in range(2, 14)]
    d = [Q(tt.get(i, 0)) for i in range(14)]
    c3 = conv(conv(c, c), c)
    return conv(c3, c)[2:], [4 * t for t in conv(c3, d)[2:]]


def gram_pair(table, M):
    """Hermite matrices for the 15-point algebra over the l-line."""
    trace = [
        sum((table[add(m, n)][i] for i, n in enumerate(BASIS)), Poly()) for m in BASIS
    ]
    H = [
        [
            sum((x * y for x, y in zip(table[add(m, n)], trace, strict=True)), Poly())
            for n in BASIS
        ]
        for m in BASIS
    ]

    def prod(A0, B0):
        return [
            [
                sum((x * y for x, y in zip(row, col, strict=True)), Poly())
                for col in zip(*B0, strict=True)
            ]
            for row in A0
        ]

    H2 = prod(prod(M, H), list(zip(*M, strict=True)))
    for mat, extra in ((H, 0), (H2, 26)):
        assert all(
            p.degree() <= 2 * (weight(BASIS[i]) + weight(BASIS[j])) + extra
            for i, row in enumerate(mat)
            for j, p in enumerate(row)
        )
    return H, H2


def interpolate(values):
    # Forward differences on 0,...,d and the binomial basis.
    ans = Poly()
    poly = Poly([1])
    x = Poly([0, 1])
    k = 0
    while values:
        ans += poly * values[0]
        poly = poly * (x - k) / (k + 1)
        k += 1
        values = [b - a for a, b in itertools.pairwise(values)]
    return ans


def char_coeffs(H, extra):
    # A k-row principal minor has l-degree at most the sum of the
    # corresponding two-sided basis weights plus k times the extra weight.
    weights = sorted((4 * weight(m) + extra for m in BASIS), reverse=True)
    degrees = [sum(weights[:k]) for k in range(16)]
    values = [[] for _ in range(16)]
    for x in range(degrees[-1] + 1):
        pol = Mat([[p(x) for p in row] for row in H]).charpoly()
        for k in range(16):
            if x <= degrees[k]:
                values[k].append(pol[15 - k])
    ans = list(map(interpolate, values))
    for x in (-1, -3):
        pol = Mat([[p(x) for p in row] for row in H]).charpoly()
        assert all(p(x) == pol[15 - k] for k, p in enumerate(ans))
    return ans


def scalar_sign(x):
    return int(x > 0) - int(x < 0)


def at_real_root(f, p, interval):
    """Sign of p at an isolated real root of square-free f."""
    lo, hi = interval
    if lo == hi:
        return scalar_sign(p(lo))
    assert f(lo) * f(hi) < 0
    common = f.gcd(p)
    if common(lo) * common(hi) < 0:
        return 0
    while True:
        bot, top = Q(0), Q(0)
        for q in reversed(p.coeffs()):
            prod = (bot * lo, bot * hi, top * lo, top * hi)
            bot, top = min(prod) + q, max(prod) + q
        if bot > 0:
            return 1
        if top < 0:
            return -1
        point = (lo + hi) / 2
        if not f(point):
            return scalar_sign(p(point))
        if f(lo) * f(point) < 0:
            hi = point
        else:
            lo = point


def signature(cf, f, interval):
    def var(signs):
        prev = 0
        n = 0
        for sign in signs:
            if sign:
                n += int(sign * prev < 0)
                prev = sign
        return n

    signs = [at_real_root(f, p, interval) for p in cf]
    return var(signs) - var([sign * (-1) ** i for i, sign in enumerate(signs)])


def real_intervals(R):
    x = sp.Symbol("L")
    pol = sp.Poly.from_list(
        list(map(int, reversed(R.numer().coeffs()))), x, domain=sp.ZZ
    )
    # Ensure that each nonsingleton interval has nonroots as both endpoints.
    sf = pol.sqf_part()
    vals = []
    for (lo, hi), mult in pol.intervals():
        if lo != hi and (sf.eval(lo) == 0 or sf.eval(hi) == 0):
            # An adjacent rational root may be an endpoint of this interval.
            # Strip it before refining the interior interval.
            p = sf
            for a0 in (lo, hi):
                if p.eval(a0) == 0:
                    p = p.exquo(sp.Poly(a0.q * x - a0.p, x, domain=sp.ZZ))
            while lo != hi and (not sf.eval(lo) or not sf.eval(hi)):
                lo, hi = sp.refine_root(p, lo, hi, steps=1)
        vals.append(((Q(str(lo)), Q(str(hi))), mult))
    return vals


def hit(f, table, M, R, full=False):
    if not R:
        # A zero determinant forces the entire common branch to have a=0.
        # Verify the affine s(l) directly on every row.
        s = -f[0][0, 0] / f[0][0, 1][0]
        assert all(
            not sum((p * s**k for (i, k), p in row.items() if not i), Poly())
            for row in f
        )
        return True, "identically zero, affine real branch"
    if R.degree() % 2 and not full:
        return True, "odd degree"
    roots = real_intervals(R)
    if not roots:
        return False, "no real l root"
    if not full and any(m % 2 for _, m in roots):
        return True, "odd local multiplicity"
    rad = R // R.gcd(R.derivative())
    H, H2 = gram_pair(table, M)
    c1 = char_coeffs(H, 0)
    c2 = char_coeffs(H2, 26)
    numbers = []
    for interval, m in roots:
        n = signature(c1, rad, interval) - signature(c2, rad, interval)
        assert 0 <= n <= min(15, m)
        if m == 1:
            assert n == 1
        numbers.append(n)
    return bool(sum(numbers)), ("real points in each fiber", numbers)


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", type=Path, default=HERE)
    ap.add_argument("--line", type=Path)
    ap.add_argument(
        "--full",
        action="store_true",
        help="also count every distinct real point of finite test cases",
    )
    args = ap.parse_args()
    forms = A.polys(args.repo)
    raw, vel, cb = data(forms)
    res = scalar_resultant()
    records = blocks()
    tests = [
        example({3: 1, 5: 1, 9: Q(7, 4)}, {4: 1, 7: Q(31, 48), 11: 1}),
        example({3: 1, 5: 1, 9: 1}, {4: 1}),
    ]
    outer_factor = None
    for i, src in enumerate(tests):
        f, params = fixed(raw, vel, cb, *src)
        table, M = reduction(f, records)
        R = determinant(M)
        val = tuple(Q(str(x)) for x in res(*params))
        if outer_factor is None:
            outer_factor = R[167] / val[1]
        assert outer_factor > 0 and R.degree() == 167 + i
        assert (R[168], R[167]) == tuple(outer_factor * v for v in val)
        print("Test", i, "degree", R.degree(), "inner coefficients", val)
    # Exercise the even-degree branch and the exact real-sign code.
    ok, reason = hit(f, table, M, R, args.full)
    assert ok
    print("Even-degree example", reason)
    # Only two real triples occur in this open family, despite equal
    # signed endpoint counts. Test directly in the ordinary coordinates.
    src = [
        [Q(y) for y in row]
        for row in [
            [12, 4, 54, 40, 114, 144, 117, 224, 4, 132, -343, -160],
            [0, 0, 4, 0, 42, 12, 166, 102, 310, 318, 240, 450],
        ]
    ]
    f, params = fixed(raw, vel, cb, *src)
    table, M = reduction(f, records)
    R = determinant(M)
    assert R.degree() == 168 and R.gcd(R.derivative()) == 1
    assert (
        len(real_intervals(R)) == 2 and R(-15) * R(-14) < 0 and R(Q(-1, 10)) * R(0) < 0
    )
    assert (R[168], R[167]) == tuple(outer_factor * Q(str(v)) for v in res(*params))
    print("Square-free degree 168 with exactly two real triples")
    # Identically zero projection and its affine branch for every l.
    src = example({3: 1, 5: 1, 9: 28, 11: Q(3, 2)}, {4: 1, 7: Q(-5, 4), 10: 14})
    f, params = fixed(raw, vel, cb, *src)
    table, M = reduction(f, records)
    R = determinant(M)
    assert not R
    ok, reason = hit(f, table, M, R)
    assert ok
    print("Infinite example", reason)
    if args.line:
        pair = json.loads(args.line.read_text(encoding="utf-8-sig"))
        assert len(pair) == 2
        src = [[Q(str(v)) for v in row] for row in pair]
        f, params = fixed(raw, vel, cb, *src)
        table, M = reduction(f, records)
        R = determinant(M)
        assert R.degree() <= 168
        assert (R[168], R[167]) == tuple(outer_factor * Q(str(v)) for v in res(*params))
        print("Degree", R.degree(), "vertical test", hit(f, table, M, R, args.full))
    print("PASS")


if __name__ == "__main__":
    main()
