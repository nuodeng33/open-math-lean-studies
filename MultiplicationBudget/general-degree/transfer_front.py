"""Eight fixed certificates for TRANSFER-FRONT.md. Python 3.10+, python-flint.

The two copies here model distinct residue positions. The first supplies
polynomials for the input-weight variations. The second propagates the
variations. Determinants are computed modulo 1009. All log bounds use
integer or rational arithmetic.
"""

from fractions import Fraction as Q
from itertools import accumulate, pairwise
from math import isqrt

from flint import nmod_mat, nmod_poly

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
P = 1009
assert all(P % v for v in range(2, isqrt(P) + 1))
X = nmod_poly([0, 1], P)

# Initial widths w0,...,w4. Both other widths are u.
# Last degree bound d6, small determinant, full determinant.
TABLE = [
    ((1, 1, 2, 5, 7), 9, 136, 455, 560),
    ((1, 1, 2, 5, 7), 8, 136, 118, 659),
    ((1, 1, 2, 5, 7), 7, 136, 813, 522),
    ((1, 2, 2, 7, 8), 8, 176, 735, 576),
    ((1, 2, 3, 6, 8), 8, 192, 609, 884),
    ((1, 1, 2, 4, 5), 5, 128, 892, 888),
    ((1, 2, 3, 6, 7), 7, 192, 552, 390),
    ((2, 2, 4, 8, 9), 9, 256, 569, 366),
]


def shape(row):
    small, u, last, _, _ = row
    w = small + (u, u)
    d = [w[0]] + [last // 2**j for j in reversed(range(6))]
    assert all(b >= 2 * a for a, b in pairwise(d))
    assert 2 * sum(w) + u <= last
    total = sum(2 * sum(w[:j]) * w[j] for j in range(1, 7)) + u * sum(w)
    sizes = [(total + j) // u for j in range(u)]
    assert sum(sizes) == total and max(sizes) <= last
    return w, d, total, sizes


def arithmetic(row, z):
    w, d, L, _ = shape(row)
    u = w[-1]
    D = Q(d[-1], 64 * u)
    J = sum((1 - Q(x, u)) ** 2 for x in w)
    assert D < z
    # log2(z)+D/z-1+J < 41/100. Test after clearing the rational exponent.
    c = Q(41, 100) - D / z + 1 - J
    a, b = c.numerator, c.denominator
    assert (z.numerator**b << max(0, -a)) < (z.denominator**b << max(0, a))
    print("u", u, "d6", d[-1], "L", L, "interval", D, z, "constant < 41/100")


def check(row):
    w, d, L, sizes = shape(row)
    u = w[-1]
    seed = 1234

    def draw():
        nonlocal seed
        seed = (48271 * seed) % 2147483647
        return seed % P

    def poly(h):
        return nmod_poly([draw() for _ in range(h + 1)], P)

    def linear(old):
        return sum((v * draw() for v in old), X * 0)

    def slots(p, h):
        q = p.truncate(h)
        return [int(v) for v in q] + [0] * (h - len(q))

    V = [X**i for i in range(w[0])]
    gates = []
    for i in range(1, 7):
        n = len(V)
        q = d[i] - d[i - 1]
        for _ in range(w[i]):
            result = poly(q) * linear(V[:n]) + poly(q) * linear(V[:n])
            assert len(result) <= d[i]
            V.append(result)
            gates.append((n, [(poly(q), [draw() for _ in range(n)]) for _ in range(2)]))
    N = len(V)
    small = int(nmod_mat([slots(p, N) for p in V], P).det())
    assert small == row[-2] != 0
    columns = []
    for j, h in enumerate(sizes):
        adj = [poly(0) for _ in V]
        out = [slots(p, h) if k == j else [0] * h for k in range(u) for p in V]
        for k in reversed(range(len(gates))):
            n, sides = gates[k]
            for coeff, weights in sides:
                multiplier = adj[w[0] + k] * coeff
                out.extend(slots(p * multiplier, h) for p in V[:n])
                for i, b in enumerate(weights):
                    adj[i] += multiplier * b
        assert len(out) == L
        columns.append(out)
    matrix = nmod_mat(
        [[value for part in v for value in part] for v in zip(*columns)], P
    )
    assert matrix.nrows() == matrix.ncols() == L
    det = int(matrix.det())
    assert det == row[-1] != 0
    print("dimensions", N, L, "determinants", small, det)


def schedule(m):
    """Additional checks of the integer schedule without making the huge circuit."""
    t = m.bit_length() - 1
    nu = isqrt(t)
    q = 1 << (t**4 - 1).bit_length()
    k = q.bit_length() - 1
    assert t**4 <= q < 2 * t**4
    dmin = Q(TABLE[0][2], 64 * TABLE[0][1])
    R0 = Q(m * t * nu, nu + 8) / (2 * dmin)
    r = int(R0).bit_length() - 1
    D = Q(m * t * nu, (nu + 8) * 2 ** (r + 1))
    assert dmin <= D < 2 * dmin and r - k > 7
    row = next(row for row in reversed(TABLE) if Q(row[2], 64 * row[1]) <= D)
    w, d, _, sizes = shape(row)
    u = w[-1]
    d0 = Q(d[-1], 64 * u)
    tau = Q(-((-q * d0) // D), q)
    assert 0 < tau <= 1 and tau >= d0 / D
    probs = [1 - tau / 2] + [tau / 2 ** (i + 1) for i in range(1, k)] + [tau / 2**k]
    mean = sum(j * v for j, v in enumerate(probs))
    assert sum(probs) == 1 and mean == tau * (1 - Q(1, q))
    S = 2 * u * q**3
    assert all((v * q * q).denominator == 1 for v in probs)
    h = sum(1 - Q(wi, u) for wi in w)
    J = sum((1 - Q(wi, u)) ** 2 for wi in w)
    M = (m - Q(m, nu * t * t)) // (S * (r + 2 - h - mean))
    a = M * S
    assert M > 0
    size = a // u
    n = sum(w) * size
    prefix = [v * size for v in sizes]
    tail = 0
    tg = {}
    counts = [int(a * v) for v in accumulate(probs)]
    for j0 in range(7, r + 1):
        a_s = counts[min(k, r - j0)]
        assert a_s % M == 0
        e = 2 * n + a_s
        assert e <= d0 * a * 2 ** (j0 - 1)
        n += a_s
        tail += e
        if r - j0 <= k:
            tg[r - j0] = tail
    U = n
    assert U == a * (r + 1 - h - mean)
    assert U + a <= m - Q(m, nu * t * t)
    assert U + a + S * (r + 2) > m - Q(m, nu * t * t)
    # In order of increasing label, assign chains in whole chunks of M.
    assigned = 0
    widths = []
    for j, frac in enumerate(probs):
        total = int(a * frac)
        lo, hi = assigned, assigned + total
        assert total % (a // (q * q)) == 0 and total % M == 0
        wj = total * tg[j] + sum(
            v * max(0, min(hi, size * (i + 1)) - max(lo, size * i))
            for i, v in enumerate(prefix)
        )
        widths.append(wj)
        assigned += total
    assert assigned == a
    B = a * U + sum(widths)
    assert B == U * U + a * U + (h - J) * a * a
    a0 = w[0] * size
    cap = -((-2 * d0 * a * 2 ** (r - k)) // a0)
    R = B + a0 * cap
    assert R > B
    for j in range(-1, k + 1):
        j0 = max(j, 0)
        later = sum(widths[j + 1 :]) if j >= 0 else sum(widths)
        height = d0 * a * 2 ** (r - j0)
        group = a * U if j < 0 else a // (q * q) * (max(prefix) + tg[j])
        assert group // M + height < R // 2
        assert 2 * height + group < R
        assert later + R - B >= height
    return TABLE.index(row)


if __name__ == "__main__":
    ends = [Q(row[2], 64 * row[1]) for row in TABLE]
    for row, end in zip(TABLE, ends[1:] + [2 * ends[0]]):
        arithmetic(row, end)
        check(row)
    seen = set()
    for T in (384, 512, 768, 1024, 1536, 2048, 4096):
        for j in range(16, 32):
            seen.add(schedule(j << (T - 4)))
    assert seen == set(range(len(TABLE)))
    print("112 integer schedules, all eight cases. PASS")
