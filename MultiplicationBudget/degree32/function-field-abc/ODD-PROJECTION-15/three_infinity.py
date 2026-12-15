"""Exact universal jet bounds for THREE-INFINITY.md, slopes 0 through 2.

Run with Python 3.12 and python-flint 0.9.0. All coefficients lie in Q
adjoined independent labels. The last, separate, --vertices check uses
the finite-field witness of THREE.md only to show nonvanishing.
"""

import itertools
import sys
from functools import cache
from math import factorial

from flint import fmpq as Rat
from flint import fmpq_mpoly_ctx

if not __debug__:
    raise RuntimeError("Keep assertions on")

names = ["x", "y", "r", "c", "A", "d", "q", "B", "s"] + [
    f"Y{i}" for i in range(30, 2, -1)
]
C = fmpq_mpoly_ctx.get(tuple(names))
x, y, r, c, A, d, q, B, s, *hh = C.gens()
zero = 0 * x
one = zero + 1
Y = {i: v for i, v in zip(range(30, 2, -1), hh)}
Y[28] = 6 * A**2 - 4 * A * Y[30] + 4 * d + Y[30] ** 2 - B
Y[32] = one
Y[31] = zero
k = (Y[30] - 3 * A) / 2
ell = (Y[29] - 3 * x) / 2
chi = (5 * A * x - A * Y[29] - x * Y[30]) / 2 + Y[27] / 3 - Y[30] * Y[29] / 6
D = [c, y, r, chi, d, x, A, zero, one]
L = [zero, ell, k, zero, one]


def at(v, i):
    return v[i] if 0 <= i < len(v) else zero


def mul(a, b, i):
    return sum((v * at(b, i - j) for j, v in enumerate(a)), zero)


def cv(a, b):
    return [mul(a, b, j) for j in range(len(a) + len(b) - 1)]


T = [one, zero]
Dr = D[::-1]
D3 = cv(cv(Dr, Dr), Dr)
T2 = [one, zero]
for i in range(2, 18):
    T2.append(Y[32 - i] + q**2 * at(D3, i - 8) - mul(Dr, T2, i))
    T.append((T2[i] - mul(T, T, i)) / 2)
M = T[12::-1]

# N and P are multiplied by q to avoid Laurent coefficients.
N = [q * q * v for v in D]
N[2] -= T[14]
N[1] -= T[15]
P = [q * v + at(N, i) for i, v in enumerate(M)]
DL = cv(D, L)
DN = cv(D, N)


def T3(a, b, c, i):
    return sum((u * mul(b, c, i - j) for j, u in enumerate(a) if i >= j), zero)


# Entries are tuples of coefficients in m. Column factors q,q,q,q,q^2/2,q^2.
@cache
def row(i):
    C1 = [(at(P, i), zero)] + [
        (at(P, i - j), q * int(i == j) + at(L, i - j)) for j in (1, 2, 4)
    ]
    C1.append((-q * DN[i], at(P, i) - q * at(DL, i)))
    rhs = [
        q**2 * Y[i] - q**2 * T3(D, M, M, i) + T3(D, N, N, i),
        2 * (T3(D, N, L, i) - q**2 * mul(D, M, i)),
        T3(D, L, L, i) - q * q * at(D, i),
    ]
    return C1 + [tuple(rhs)]


H = T[13]
G = T[17] + k * T[15] + ell * T[14]
U = H.derivative(1)


def mix(i, j, co1, co2):
    return [
        tuple(co1 * a + co2 * b for a, b in zip(f, g)) for f, g in zip(row(i), row(j))
    ]


@cache
def mat(key):
    out = [row(i) for i in (16, 13, 11, 9, 7)]
    if key == "D":
        return [v[:5] for v in out]
    out.append(
        {
            "A": lambda: row(14),
            "F": lambda: mix(5, 8, 1, -x),
            "G": lambda: mix(3, 8, 1, -chi),
        }[key]()
    )
    return out


# Exact untruncated determinant, used for m^1,m^2 of the slot 14 row.
def det(L, i):
    n = len(L)

    @cache
    def ev(cols, a):
        if a < 0:
            return zero
        if not cols:
            return one if a == 0 else zero
        return sum(
            (
                (-1) ** (j + len(cols) - 1) * p * ev(cols[:j] + cols[j + 1 :], a - k)
                for j, c in enumerate(cols)
                for k, p in enumerate(L[len(cols) - 1][c])
                if p and k <= a
            ),
            zero,
        )

    return ev(tuple(range(n)), i)


# Weighted homogeneous parts before the high substitution.
NEG = -99999
ZZ = 0 * x


@cache
def pieces(key, i, j, k):
    return powers(mat(key)[i][j][k])


def powers(f0):
    by = {}
    for mon, c0 in f0.terms():
        xx = tuple(int(u) for u in mon[:4])
        by.setdefault(xx, {})[mon] = c0
    return {e: C.from_dict(v) for e, v in by.items()}


def wt(v, m):
    return sum(i * j for i, j in zip(v, m))


def parts(f0, m):
    by = {}
    for k, v in f0.items():
        d = wt(k, m)
        by[d] = by.get(d, ZZ) + v
    return by


def aug(key, m, limit=4):
    """For each m degree, bound its weight and compute the top layers.

    bd uses the maximum over the Laplace expansion. cf sums all terms
    at a specified weight, dropping only branches below that weight.
    """
    matrix = mat(key)
    n = len(matrix)

    @cache
    def pe(i, j, k):
        return parts(pieces(key, i, j, k), m)

    def walk(B, h):
        for i, j in enumerate(B):
            for r0 in range(min(h + 1, len(matrix[len(B) - 1][j]))):
                a = pe(len(B) - 1, j, r0)
                if a:
                    yield (-1) ** (i + len(B) - 1), a, B[:i] + B[i + 1 :], h - r0

    @cache
    def bd(cols, h):
        if not cols:
            return 0 if h == 0 else NEG
        return max([max(a) + bd(t, v) for _, a, t, v in walk(cols, h)] + [NEG])

    @cache
    def cf(cols, h, d):
        if not cols:
            return ZZ + int(h == d == 0)
        out = ZZ
        for eps, a, t, v in walk(cols, h):
            high = bd(t, v)
            for j, w in a.items():
                if j + high >= d:
                    out += eps * w * cf(t, v, d - j)
        return out

    def result(h, L):
        E = tuple(range(n))
        top = bd(E, h)
        return {top - l: cf(E, h, top - l) for l in range(L)}

    if type(limit) == int:
        limit = [limit] * (4 if key != "D" else 1)
    out = [result(h, L) for h, L in enumerate(limit)]
    cf.cache_clear()
    pe.cache_clear()
    bd.cache_clear()
    return out


# Substitute U=3t/4 and clear K powers, retaining four layers.


def multiply(t, u):
    return [sum((t[j] * u[i - j] for j in range(i + 1)), ZZ) for i in range(len(t))]


def power1(t):
    return [one] + [ZZ] * (len(t) - 1)


def series_pow(t, h):
    if h == 0:
        return power1(t)
    if h == 1:
        return t
    return multiply(series_pow(t, h - 1), t)


def shift_centre(v, a, b, top, order):
    out = [{} for _ in range(order)]
    for mon, co in v.terms():
        d = int(mon[0]) * b + int(mon[8]) * a
        assert d <= top, (str(v)[:120], d, top)
        if d <= top - order:
            continue
        t = list(mon)
        t[0] = 0
        t = tuple(t)
        out[top - d][t] = out[top - d].get(t, Rat(0)) + co
    return [C.from_dict(vv) for vv in out]


@cache
def basic(weight, ordr):
    X, Y, _R, CW = weight
    a = 3 * X - Y
    us = 3 * s / 4
    rr = s - 4 * U.subs({"r": 0}) / 3
    subs_r = [rr if j == 2 else vv for j, vv in enumerate(C.gens())]
    v = H.subs({"y": 0}).compose(*subs_r)

    def sub(f0, m):
        out = ZZ
        for i in range(m + 1):
            z = f0.subs({"y": 0}).compose(*subs_r)
            out += z * us ** (m - i) * (-v) ** i / factorial(i)
            f0 = f0.derivative(1)
        assert not f0
        return out

    sh = sub(G.derivative(3), 1)
    num = sub(G.subs({"c": 0}), 2)
    tops = (a, 3 * X, 2 * X, 3 * X + a, 3 * X + 2 * a + CW)
    return [
        shift_centre(q, a, X, m, ordr) for q, m in zip([us, -v, rr, sh, -num], tops)
    ]


@cache
def dataset(key, mode, order):
    if key == "A":
        v = aug(key, mode, (order, 0, 0))
        for i in (1, 2):
            v[i] = parts(powers(det(mat("A"), i)), mode)
        return v
    return aug(key, mode, order)


def cleared(key, mode, order):
    X, Y, _R, _c = mode
    a = 3 * X - Y
    K = 3 * X + 3 * a
    src = dataset(key, mode, order)
    U0, V0, rr, S0, N0 = basic(mode, order)

    @cache
    def factor(p, j, l, d):
        assert 2 * p >= j + d and p >= d, (key, p, j, d)
        # K^p y^j r^l c^d = U^(2p-j-d) (-V)^j r^l Sigma^(p-d) (-B0)^d
        tt = power1(U0)
        for v, t in zip((U0, V0, rr, S0, N0), (2 * p - j - d, j, l, p - d, d)):
            if t:
                tt = multiply(tt, series_pow(v, t))
        return tt

    ans = []
    for i, v in enumerate(src):
        p = (1 if key == "D" else 3 if key == "A" else 4) - i
        top = max(v)
        out = [ZZ] * order
        for idx in range(order):
            if top - idx not in v:
                continue
            for (x0, j, l, d), f0 in powers(v[top - idx]).items():
                s0 = f0.subs({nm: 1 for nm in ["x", "y", "r", "c"]})
                terms = factor(p, j, l, d)
                for zz in range(order - idx):
                    out[idx + zz] += s0 * terms[zz]
        ans.append((top + p * K, out))
    return ans


modes = [(1, 3, 2, 4), (3, 7, 6, 8), (1, 2, 2, 2), (1, 1, 2, 2)]


# Blow up along a specified series, with s the new free coefficient.
def nextjet(pol, centre):
    out = [ZZ for _ in pol]
    vec = list(C.gens())
    vec[8] = centre
    for j, y in enumerate(pol):
        for i in range(len(pol) - j):
            if not y:
                break
            out[i + j] += s**i * y.compose(*vec) / factorial(i)
            y = y.derivative(8)
    return out


def leading(p0):
    return next(((i, t) for i, t in enumerate(p0) if t), (-1, ZZ))


def solve(L):
    h = leading(L)[1]
    a = h.derivative(8)
    b = h - a * s
    assert b.degrees()[8] <= 0 < h.degrees()[8]
    v, w = divmod(-b, a)
    assert not w
    return v


def bounds(left, right):
    """Sylvester determinant bound. The two inputs are z coefficient degrees."""
    m, n = len(left) - 1, len(right) - 1
    r = [
        [NEG] * j + v + [NEG] * (l - 1 - j)
        for v, l in ((left, n), (right, m))
        for j in range(l)
    ]
    return max(
        sum(v[t] for v, t in zip(r, w0)) for w0 in itertools.permutations(range(m + n))
    )


expected = [
    [(135, 94), (129, 88), (127, 85), (125, 82), (125, 85), (123, 82)],
    [(419, 294), (413, 291), (407, 288)],
    [(148, 103), (147, 99)],
    [(187, 130), (181, 127), (175, 124), (186, 126), (181, 127)],
]


def analyze(index):
    W = modes[index]
    a = 3 * W[0] - W[1]
    b = W[0]
    n = 4
    table = {
        key + str(j): (d0, v)
        for key in ("D", "F", "G", "A")
        for j, (d0, v) in enumerate(cleared(key, W, n))
    }
    table["S"] = (3 * b + a, basic(W, n)[3])
    first = {key: t for key, (_, t) in table.items()}
    result = []

    def advance(jets, rt):
        return {key: nextjet(t, rt) for key, t in jets.items()}

    def log_bounds(deg):
        F0, G0, A0 = (
            [deg[key + str(j)] for j in range(count)]
            for key, count in (("F", 4), ("G", 4), ("A", 3))
        )
        J = [b + max(i, j) for i, j in zip(F0, G0)]
        dd = deg["D0"]
        result.append((bounds(F0, G0) - 2 * dd, bounds(A0, J) - 2 * dd))

    def record(jets):
        # The denominator weight must be exact. Vanishing through the
        # truncation only gives an upper bound on a numerator weight.
        assert any(jets["D0"])
        log_bounds(
            {
                key: table[key][0] - next((i for i, w0 in enumerate(t) if w0), n)
                for key, t in jets.items()
            }
        )

    record(first)
    if index in (0, 3):
        c0 = -B * (4 * A - Y[30]) / 4 if index == 0 else ZZ - Rat(5, 12)
        assert c0
        sub1 = advance(first, c0)
        record(sub1)
        centers = []
        for key in ("S", "D0") if index == 0 else ("S",):
            c1 = solve(sub1[key])
            assert c1 not in centers
            centers.append(c1)
            sub2 = advance(sub1, c1)
            record(sub2)
            if index == 0:
                c2 = solve(sub2["G0" if key == "S" else "D0"])
                record(advance(sub2, c2))
    if index in (1, 2, 3):
        divs = {
            1: [(25 * B**3 + 132 * s**3, 2)],
            2: [(5 * B**2 - 12 * (11 * A - 3 * Y[30]) * s**2, 1)],
            3: [(30 * s**2 + 54 * s + 25, 1), (30 * s**2 + 40 * s + 11, 1)],
        }[index]
        if index == 3:
            assert divs[0][0].resultant(divs[1][0], 8)
            assert all(t.subs({"s": Rat(-5, 12)}) for t, _ in divs)
        for f0, orders in divs:
            assert f0.subs({"s": 0}) and f0.resultant(f0.derivative(8), 8)

            def exponent(t, f0=f0):
                if not t:
                    return n
                v = 0
                while True:
                    tt, rem = divmod(t, f0)
                    if rem:
                        return v
                    v += 1
                    t = tt

            # Leading Delta is either a unit at every root, or has
            # one simple zero there. For the latter, only step 1 occurs.
            den = first["D0"][0]
            if den.resultant(f0, 8):
                drop = 0
            else:
                assert not den % f0
                assert den.derivative(8).resultant(f0, 8) and orders == 1
                drop = 1
            for depth in range(1, orders + 1):
                deg = {
                    key: top
                    - min([u0 + depth * exponent(t) for u0, t in enumerate(vec)] + [n])
                    for key, (top, vec) in table.items()
                }
                assert deg["D0"] == table["D0"][0] - drop
                log_bounds(deg)
    assert result == expected[index], result
    print("weights", b, a, "arc bounds", result, flush=True)
    return result


vertices = [
    [(0, 135), (7, 135), (25, 123), (39, 109), (75, 37), (76, 34), (78, 26)],
    [(0, 94), (6, 94), (15, 88), (27, 76), (50, 30), (54, 18)],
]


def check_budget():
    # Remaining three bounds come from THREE / THREE-VERTICAL.
    slopes = [(1, 0), (3, 2), (1, 1), (1, 2), (1, 3), (1, 4), (0, 1)]
    tops = [a[0] for a in expected] + [(262, 180), (338, 234), (78, 54)]
    for j, chain in enumerate(vertices):
        assert all(
            max(a * k + b * i for i, k in chain) == top[j]
            for (a, b), top in zip(slopes, tops)
        )
        assert all(
            sum(a * k + b * i == top[j] for (a, b), top in zip(slopes, tops))
            >= (1 if i == 0 else 2)
            for i, k in chain
        )
    left, right = vertices
    budget = left[-1][1] * right[-1][0] + sum(
        max((u0 - i) * w0 + (k - m) * j for j, w0 in right)
        for (i, k), (u0, m) in itertools.pairwise(left)
    )
    assert budget == 10596

    def charge(mode, parents):
        values = expected[mode]
        costs = []
        for j, t in enumerate(parents, 1):
            costs.append(tuple(a0 - b0 for a0, b0 in zip(values[t], values[j])))
        for j, (p0, q0) in enumerate(costs, 1):
            children = [item for item, k0 in zip(costs, parents) if k0 == j]
            assert p0 >= sum(a0 for a0, _ in children) and q0 >= sum(
                b0 for _, b0 in children
            )
        return [p0 * q0 for p0, q0 in costs]

    first = sum(charge(0, [0, 1, 2, 1, 4]))
    second = 3 * sum(charge(1, [0, 1])) // 3
    third = 2 * sum(charge(2, [0]))
    d0, d1, d2, d3 = charge(3, [0, 1, 0, 0])
    fourth = d0 + d1 + 2 * (d2 + d3)
    assert [first, second, third, fourth] == [66, 36, 8, 80]
    total = budget - first - second - third - fourth - 1 - 46
    assert total == 10359 and total - 4932 - 4272 == 1155
    print(
        "budget",
        budget,
        "nonvertical losses",
        first,
        second,
        third,
        fourth,
        1,
        "vertical",
        46,
    )


def check_vertices():
    # Nonzero extreme coefficients in one specialization suffice.
    import three_bound as tb

    rows = tb.data2()
    off = tb.Poly([int(v[0]) for v in rows[0]], tb.p) / rows[0][0][1]
    for chain, pol in zip(vertices, rows[5:7]):
        series = tb.shift(pol, off)
        assert all(series[j][i] for j, i in chain)
    print("All extreme coefficients are nonzero in the witness.")


if __name__ == "__main__":
    for idx in range(4):
        analyze(idx)
    check_budget()
    if "--vertices" in sys.argv:
        check_vertices()
