"""Vertical edge and weights (1,3), (1,4) in THREE-VERTICAL.md.

All computations use Q-polynomials. The variables in a substitution on the
right hand side are the new variables (simultaneous substitution).
"""

from functools import cache
from itertools import permutations
from math import factorial

from flint import fmpq_mpoly_ctx

if not __debug__:
    raise RuntimeError("Keep assertions on")

names = ["x", "y", "r", "c", "A", "d", "q", "k", "e", "H", "u", "m"]
slots = [3, *range(5, 27), 28]
ctx = fmpq_mpoly_ctx.get(tuple(names + [f"Y{i}" for i in slots]))
gens = ctx.gens()
x, y, r, c, A, d, q, k, e, H, u, m, *labels = gens
zero, one = ctx.constant(0), ctx.constant(1)
Y = [zero] * 33
for i, v in zip(slots, labels, strict=True):
    Y[i] = v
Y[32], Y[30], Y[29] = one, 3 * A + 2 * k, 2 * e
Y[27] = 3 * H + 3 * A * e + Y[30] * e
ell, chi = e - 3 * x / 2, (A - k) * x + H
D = [c, y, r, chi, d, x, A, zero, one]
L = [zero, ell, k, zero, one]


def sub(f, **values):
    return f.compose(*(values.get(n, v) for n, v in zip(ctx.names(), gens, strict=True)))


def at(a, i):
    return a[i] if 0 <= i < len(a) else zero


def conv(a, b):
    return [sum(v * at(b, i - j) for j, v in enumerate(a)) for i in range(len(a) + len(b) - 1)]


# D T^2 = Y + q^2 D^3 at X=infinity, through the last required term.
D3 = conv(D, conv(D, D))
T, T2 = [one], [one]
for i in range(1, 18):
    v = Y[32 - i] + q**2 * at(D3, 32 - i)
    v -= sum(D[8 - j] * T2[i - j] for j in range(1, min(8, i) + 1))
    T.append((v - sum(T[j] * T[i - j] for j in range(1, i))) / 2)
    T2.append(v)
assert T[5] == chi + A * ell + x * k
F, G = T[13], T[17] + k * T[15] + ell * T[14]
assert F.degrees()[1:4] == (1, 1, 0) and G.degrees()[3] == 1
assert F.derivative("r").derivative("y") == 3 * one / 4
y0 = y - 4 * F.derivative("r") / 3
assert not y0.derivative("y")
Gc = G.derivative("c")
assert Gc.derivative("r") == 3 * (e - 2 * x) / 2
assert G.degrees()[2] == 2
assert G.derivative("r").derivative("r") / 2 == 3 * (2 * x - e) * (A - k) / 4 - 3 * H / 8


def matrix():
    # The first four columns are multiplied by q. Column 5 by q^2 / 2,
    # the last by q^2. N in this function is q N_0 of FOUR.
    M = T[12::-1]
    M[0] += m
    N = [q**2 * a + m * at(L, i) for i, a in enumerate(D)]
    N[1] -= T[15]
    N[2] -= T[14]
    P = [q * a + at(N, i) for i, a in enumerate(M)]
    DN = conv(D, N)
    DN2 = conv(DN, N)
    DM2 = conv(D, conv(M, M))

    def row(i):
        return [at(P, i - j) for j in (0, 1, 2, 4)] + [
            -q * DN[i] + m * at(P, i), q**2 * (Y[i] - DM2[i]) + DN2[i]
        ]

    def mix(i, a, j, b):
        return [a * s + b * t for s, t in zip(row(i), row(j), strict=True)]

    B = [row(i) for i in (16, 13, 11, 9, 7)]
    assert all(not f.derivative("m") for rr in B for f in rr[:5])
    return B + [mix(5, 1, 8, -x), mix(3, 1, 8, -chi), row(14), mix(3, x, 5, -chi)]


# (weights of x,y,r,c,m), maximum retained distance from the top.
modes = {
    "V": ((0, 0, 1, 1, 2), 1),
    "B": ((0, 0, 1, 2, 2), 1),
    "B2": ((0, 0, 1, 3, 3), 2),
    "S3": ((1, 1, 3, 3, 6), 3),
    "S4": ((1, 1, 4, 4, 8), 4),
}


def partition(f):
    # Group terms by weight in all five filtrations with just one scan.
    groups = {mode: {} for mode in modes}
    for v, coeff in f.terms():
        for mode, ((wx, wy, wr, wc, wm), depth) in modes.items():
            wt = wx * v[0] + wy * v[1] + wr * v[2] + wc * v[3] + wm * v[11]
            table = groups[mode]
            if not table or wt >= max(table) - depth:
                table.setdefault(wt, {})[v] = coeff
    return {
        mode: {j: ctx.from_dict(a) for j, a in table.items() if j >= max(table) - modes[mode][1]}
        for mode, table in groups.items()
    }


def determinant(mat, depth):
    # Even if the top sum cancels, its key is kept as the degree bound.
    @cache
    def minor(cols):
        if not cols:
            return {0: one}
        terms = []
        for j, col in enumerate(cols):
            for p, a in mat[len(cols) - 1][col].items():
                for s, b in minor(cols[:j] + cols[j + 1:]).items():
                    terms.append((p + s, (-1) ** (j + len(cols) - 1), a, b))
        out = {}
        if terms:
            floor = max(t[0] for t in terms) - depth
            for deg, sign, a, b in terms:
                if deg >= floor:
                    out[deg] = out.get(deg, zero) + sign * a * b
        return out

    return minor(tuple(range(len(mat))))


def coefficients(f, name, count):
    seq = []
    for j in range(count):
        seq.append(f.subs({name: 0}) / factorial(j))
        f = f.derivative(name)
    return seq


def expand(table, values, depth, scale):
    # A key one below the top costs scale powers of u. All substituted
    # shapes are regular power series with independent tail parameters.
    out = [zero] * (scale * (depth + 1))
    for deg, v in table.items():
        start = scale * (max(table) - deg)
        for j, t in enumerate(coefficients(sub(v, **values), "u", len(out) - start)):
            out[start + j] += t
    return out


def profile(seq, length):
    columns = zip(*(coefficients(f, "m", length) for f in seq), strict=True)
    return [next((i for i, v in enumerate(col) if v), len(seq)) for col in columns]


def sylvester_cost(a, b, leading=None):
    # Coefficients are in ascending order, so the determinant sign is
    # immaterial. When leading is supplied also compute the minimum layer.
    M, N = len(a) - 1, len(b) - 1
    rows = [(i, f) for f, n in ((a, N), (b, M)) for i in range(n)]
    terms = []
    for perm in permutations(range(M + N)):
        cols = [j - i for j, (i, _) in zip(perm, rows, strict=True)]
        if all(0 <= j < len(f) for j, (_, f) in zip(cols, rows, strict=True)):
            cost = sum(f[j] for j, (_, f) in zip(cols, rows, strict=True))
            terms.append((cost, perm, cols))
    low = min(t[0] for t in terms)
    if leading is None:
        return low
    total = zero
    for cost, perm, cols in terms:
        if cost == low:
            prod = one
            for i, j in enumerate(cols):
                seq = leading[0 if i < N else 1]
                index = rows[i][1][j]
                assert index < len(seq)
                prod *= coefficients(seq[index], "m", j + 1)[j]
            total += (-1) ** sum(a > b for i, a in enumerate(perm) for b in perm[i + 1:]) * prod
    return total


def substitutions(mode, b):
    if mode.startswith("S"):
        s = int(mode[-1])
        f = partition(F)[mode]
        g = partition(G)[mode]
        assert max(f) <= s + 1 and f[s + 1].derivative("y") == 3 * r / 4
        assert max(g) == 2 * s + 1
        assert g[2 * s + 1] == -3 * r * x * (c - (A - k) * r / 2)
        C0 = (A - k) * r / 2
        C1 = -r * H / 8 + (5 * (A - 3 * k) / 12 if s == 3 else zero)
        assert sub(g[2 * s], x=one, c=C0) == 3 * r * C1
        return dict(x=one, c=C0 + C1 * u + c * u**2)
    # Rename H=e*H in the finite-x checks to keep denominators constant.
    x0 = 2 * e / b
    values = dict(x=x0 + x * u, y=sub(y0, x=x0, H=e * H) + y * u, r=one, H=e * H)
    if b != 4:
        values["c"] = (A - k) / 2 - H * b / (4 * (4 - b)) + c * u
    return values


# b, scale, wt(K), wt(det M5), minimum coefficient orders, P and Q bounds
cases = {
    "V": [
        (7, 1, 4, 1, ("2111", "1000", "111", "1000"), (76, 53)),
        (5, 1, 4, 2, ("2210", "1100", "121", "1100"), (75, 51)),
        (3, 1, 4, 1, ("2111", "1011", "112", "1012"), (76, 51)),
        (3, 2, 8, 3, ("3211", "1011", "123", "1012"), (153, 103)),
    ],
    "B": [(4, 1, 3, 3, ("0001", "0001", "022", "0001"), (71, 51))],
    "B2": [(4, 1, 2, 4, ("1111", "0001", "133", "0001"), (69, 48))],
    "S3": [(0, 1, 13, 8, ("4311", "1000", "233", "1000"), (262, 180))],
    "S4": [(0, 1, 17, 10, ("5411", "2000", "244", "2000"), (338, 234))],
}
tops = {
    "V": (2, 8, 8, 6, 8),
    "B": (3, 9, 10, 8, 10),
    "B2": (4, 13, 14, 11, 14),
    "S3": (9, 28, 28, 21, 29),
    "S4": (11, 36, 36, 27, 37),
}


def intersection(first, second):
    # Minimum of mn + (a-m)_+ (b-n)_+, with m,n at least the first orders
    # and a,b the total orders at a specified infinitely near point.
    x0, y0 = first
    a, b = second
    return min(
        i * j + max(0, a - i) * max(0, b - j)
        for i in range(x0, max(x0, a) + 1)
        for j in range(y0, max(y0, b) + 1)
    )


def check():
    vertical = {}
    entries = [[partition(f) for f in row] for row in matrix()]
    for mode, (weights, depth) in modes.items():
        mat = [[f[mode] for f in row] for row in entries]
        matrices = [[row[:5] for row in mat[:5]]] + [mat[:5] + [row] for row in mat[5:]]
        tables = [determinant(B, depth) for B in matrices]
        assert tuple(map(max, tables)) == tops[mode]
        if mode == "V":
            base = x * (x - 2 * e) * ((A - k) * r - 2 * c) + (5 * x - 2 * e) * r * H
            assert tables[0][2] == 3 * r * q**5 * (x - 2 * e) * base / 32
            assert x * (x - 2 * e) + 2 * (2 * x - e) * (5 * x - 2 * e) == (
                (7 * x - 2 * e) * (3 * x - 2 * e)
            )
        for b, scale, K, det, expected, answer in cases[mode]:
            vals = substitutions(mode, b)
            detseq, *seqs = [expand(t, vals, depth, scale) for t in tables]
            orders = [profile(t, j) for t, j in zip(seqs, [4, 4, 3, 4], strict=True)]
            assert tuple("".join(map(str, f)) for f in orders) == expected
            T0, T1, T2, T3, T4 = [t * scale for t in tops[mode]]
            assert next(i for i, v in enumerate(detseq) if v) == T0 - det
            if b == 4:
                assert detseq[0] == -27 * c * e**3 * q**5 / 128
            if mode == "S4":
                assert detseq[1] == 63 * H * r**2 * q**5 / 128
            if mode == "S3":
                W = 63 * r * H + 5 * A - 15 * k
                W1 = 3 * r * H + 5 * A - 15 * k
                assert detseq[1] == r * W * q**5 / 128
                lp = sylvester_cost(*orders[:2], leading=seqs[:2])
                lq = sylvester_cost(*orders[2:], leading=seqs[2:])
                assert lp * 2**68 == -112446826171875 * W**3 * r**25 * q**27
                assert lq * 2**52 == 22143375 * W**3 * W1**3 * r**16 * q**25
            p, qcost = sylvester_cost(*orders[:2]), sylvester_cost(*orders[2:])
            w = weights[-1] * scale
            P = 13 * K + 3 * (T1 + T2) - 9 * w - 2 * det - p
            Q = 9 * K + 3 * T3 + 2 * T4 - 6 * w - 2 * det - qcost
            assert (P, Q) == answer
            if b:
                vertical[b, scale == 2 or mode == "B2"] = (78 * scale - P, 54 * scale - Q)
            print(mode, b, scale, "losses", p, qcost, "bounds", P, Q)
    charges = [
        intersection(vertical[b, False], vertical.get((b, True), (0, 0)))
        for b in (7, 5, 3, 4)
    ]
    assert charges == [2, 9, 8, 27] and sum(charges) == 46
    print("Vertical intersection charge", sum(charges))


if __name__ == "__main__":
    check()
