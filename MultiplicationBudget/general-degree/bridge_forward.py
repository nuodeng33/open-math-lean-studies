"""Independent forward integer interval proof for the degree-12 recurrence.

Python 3.9+ only. Run with bridge_centers.json as the sole argument or
put it next to this file. Use --augmented for the additional constrained seed in bridge_augmented.json.
"""

import json
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
BITS = 224
S = 1 << BITS
RAD = S >> 70
ZERO = (0, 0)
ONE = (S, S)


# Endpoints are integers divided by S, all rounding is directed outwards.
def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def neg(a):
    return -a[1], -a[0]


def mul(a, b):
    if a == ZERO or b == ZERO:
        return ZERO
    if a == ONE:
        return b
    if b == ONE:
        return a
    lo, hi = a
    p, q = b
    c = (lo * p, lo * q, hi * p, hi * q)
    return min(c) // S, -((-max(c)) // S)


# Dual numbers consisting of one value interval and one derivative interval.
z = (ZERO, ZERO)
one = (ONE, ZERO)


def dm(u, v):
    if u == z or v == z:
        return z
    return mul(u[0], v[0]), add(mul(u[1], v[0]), mul(u[0], v[1]))


def da(u, v):
    return add(u[0], v[0]), add(u[1], v[1])


def dn(u):
    return neg(u[0]), neg(u[1])


def mon(i):
    return [z] * i + [one]


def linear(*terms):
    out = [z] * max((len(p) for a, p in terms), default=0)
    for a, p in terms:
        for j, c in enumerate(p):
            out[j] = da(out[j], dm(a, c))
    return out


def product(f, g):
    out = [z] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        if x == z:
            continue
        for j, y in enumerate(g):
            if y != z:
                out[i + j] = da(out[i + j], dm(x, y))
    return out


def diff_squares(f, g):
    # Expanded for differentiation. The actual wiring uses (f-g)(f+g).
    return linear((one, product(f, f)), (dn(one), product(g, g)))


def check_vanish(p, n):
    assert len(p) == n + 7
    for x, y in p[n + 1 :]:
        assert x[0] <= 0 <= x[1] and y[0] <= 0 <= y[1]


def evaluate(k, box, direction):
    p = [(u, ONE if i == direction else ZERO) for i, u in enumerate(box)]

    def form(start, basis):
        assert start + len(basis) <= len(p)
        return linear(*zip(p[start : start + len(basis)], basis))

    # Exact expanded forms of the first three products from SEVEN-42.
    C = linear((one, mon(4)), (p[0], mon(3)))
    T = linear((one, mon(6)), (p[1], mon(5)), (p[2], mon(3)))
    H = [mon(0), mon(1), mon(2), C, T]
    D = diff_squares(linear((one, T), (one, form(3, H[1:4]))), form(6, H[1:4]))
    for l in (4, 3, 2, 1, 0):
        h = H[l]
        D = linear((one, D), (dn(D[len(h) - 1]), h))
    W = H + [D]
    P, Q = [
        diff_squares(linear((one, D), (one, form(j, H[1:]))), form(j + 4, H[1:]))
        for j in (9, 17)
    ]
    delta = linear((one, Q), (dn(one), P))
    check_vanish(delta, 18)
    F = linear((one, P), (p[25], delta), (one, form(27, W)))
    G = linear((p[26], delta), (one, form(33, W)))
    first = linear((one, product(F, G)), (one, form(39, W)))
    check_vanish(first, 42)
    V = W + [P, Q]
    Y = [first]
    for i in range(k):
        offset = 45 + 13 * i
        tail = 45 + 13 * k + i * (i - 1) // 2
        A = linear((one, D), (one, form(offset, H)))
        # Y[:i] is Y_0,...,Y_(i-1), never the factor Y_i itself.
        corr1 = form(offset + 5, V)
        corr2 = form(tail, Y[:i])
        sign = (one, dn(one))[i % 2]
        Y.append(linear((one, product(A, Y[i])), (sign, corr1), (sign, corr2)))
        check_vanish(Y[-1], 42 + 12 * (i + 1))
    return Y[k], V + Y[:k], T


def precondition(matrix):
    # The preconditioner itself is calculated only with integer divisions.
    # Its precision is immaterial because it is verified afterwards.
    n = len(matrix)
    A = [
        [(a + b) // 2 for a, b in row] + [S * int(i == j) for j in range(n)]
        for i, row in enumerate(matrix)
    ]
    for j in range(n):
        k = max(range(j, n), key=lambda i: abs(A[i][j]))
        A[j], A[k] = A[k], A[j]
        u = A[j][j]
        assert u
        A[j] = [x * S // u for x in A[j]]
        for i in range(n):
            if i == j:
                continue
            v = A[i][j]
            if v:
                A[i] = [x - (v * y // S) for x, y in zip(A[i], A[j])]
    return [row[n:] for row in A]


def abs_dot(row, col, offset=0):
    # Exact interval dot product in units S^{-2}, without rounding.
    a = b = -offset
    assert len(row) == len(col)
    for x, (l, h) in zip(row, col):
        if x < 0:
            l, h = h, l
        a += x * l
        b += x * h
    return max(abs(a), abs(b))


def defect(A, M):
    cols = list(zip(*M))
    n = len(A)
    assert len(cols) == n == len(M) and all(len(row) == n for row in M)
    return max(
        sum(abs_dot(row, col, S * S if i == j else 0) for j, col in enumerate(cols))
        for i, row in enumerate(A)
    )


def power(u):
    assert u >= 0
    return u.bit_length() - 2 * BITS


def column_set(rows):
    # Select a full-rank subset of the low columns using approximate
    # elimination, then verify invertibility in the full Jacobian.
    A = [[(l + h) // 2 for l, h in row] for row in rows]
    chosen = []
    for i in range(len(A)):
        j = max(
            (j for j in range(len(A[0])) if j not in chosen), key=lambda j: abs(A[i][j])
        )
        t = A[i][j]
        assert t
        chosen.append(j)
        for k in range(i + 1, len(A)):
            u = A[k][j]
            A[k] = [x - u * y // t for x, y in zip(A[k], A[i])]
    return chosen


def certify(k, entry):
    fixed, nums = entry
    r = 42 + 12 * k
    assert len(nums) == 45 + 13 * k + k * (k - 1) // 2
    active = [i for i in range(len(nums)) if i not in fixed]
    assert len(active) == r + 1 and len(active) + len(fixed) == len(nums)
    assert all(type(x) == int for x in nums + fixed)
    center = [(v << (BITS - 120),) * 2 for v in nums]
    box = [
        (l - RAD, h + RAD) if i in active else (l, h) for i, (l, h) in enumerate(center)
    ]
    y, _, _ = evaluate(k, center, None)
    f = [u for u, _ in y[: r + 1]]
    f[r] = add(f[r], neg(ONE))
    cols = []
    extra = {6: []}
    if k >= 4:
        extra[12] = []
    for j in active:
        y, old, T = evaluate(k, box, j)
        cols.append([v for u, v in y[: r + 1]])
        for step, step_columns in extra.items():
            A = T if step == 6 else product(T, T)
            ext = product(y, A)
            check_vanish(ext, r + step)
            step_columns.append([v for u, v in ext[: r + step + 1]])
    J = list(zip(*cols))
    inverse = precondition(J)
    q = defect(inverse, J)
    e = max(abs_dot(row, f) for row in inverse)
    assert len(old) == 8 + k

    def row(i):
        return [f[i][0] if i < len(f) else ZERO for f in old]

    residues = [row(i) for i in range(8 + k)]
    rho = defect(precondition(residues), residues)
    print(
        "k, gates, degree, residue dimension",
        k,
        7 + k,
        r,
        len(old),
        "fixed",
        fixed,
        "strict exponents",
        power(q),
        power(e),
        power(rho),
        flush=True,
    )
    assert q << 10 < S * S and e << 80 < S * S and rho << 10 < S * S
    assert q + (e << 70) < S * S
    for step, xcols in extra.items():
        sel = column_set(residues[:step])
        for j in sel:
            xcols.append([row(i)[j] for i in range(r + step + 1)])
        M = list(zip(*xcols))
        assert len(M) == r + step + 1
        bound = defect(precondition(M), M)
        print(
            "full Jacobian after one extra step",
            step,
            "order",
            len(M),
            "low columns",
            sel,
            "defect < 2^",
            power(bound),
            flush=True,
        )
        assert bound < S * S


constraints = (10, 8, 7)


def first_jet(y, d):
    return y[:103] + [d[i] for i in constraints]


def certify_augmented(entry):
    fixed, nums = entry
    assert len(nums) == 120 and len(fixed) == 14
    assert fixed == [3, 26, 35, 55, 56, 63, 89, 102, 107, 108, 114, 117, 118, 119]
    assert all(type(x) == int for x in nums + fixed)
    active = [i for i in range(len(nums)) if i not in fixed]
    assert len(active) == 106
    center = [(v << (BITS - 120),) * 2 for v in nums]
    box = [
        (l - RAD, h + RAD) if i in active else (l, h) for i, (l, h) in enumerate(center)
    ]
    y, old, _ = evaluate(5, center, None)
    assert len(old) == 13
    f = [u for u, v in first_jet(y, old[5])]
    f[102] = add(f[102], neg(ONE))
    cols = []
    extcols = []
    for j in active:
        y, old, _ = evaluate(5, box, j)
        d = old[5]
        assert len(d) == 13 and d[12] == one
        cols.append([v for u, v in first_jet(y, d)])
        # Differential of D*Y_5 including variation of D, on all 106 variables.
        ext = product(y, d)
        check_vanish(ext, 114)
        extcols.append([v for u, v in ext[:115]] + [d[i][1] for i in constraints])
    J = list(zip(*cols))
    inverse = precondition(J)
    q = defect(inverse, J)
    e = max(abs_dot(row, f) for row in inverse)
    print("full order", len(J), "q,e strict exponents", power(q), power(e), flush=True)
    assert q << 10 < S * S and e << 80 < S * S and q + (e << 70) < S * S
    for k in [13, 12]:
        L = old if k == 13 else old[:5] + old[6:]
        assert len(L) == k
        mat = [[p[i][0] if i < len(p) else ZERO for p in L] for i in range(k)]
        rho = defect(precondition(mat), mat)
        print(
            "residue count",
            k,
            "D removed",
            k == 12,
            "defect < 2^",
            power(rho),
            flush=True,
        )
        assert rho << 10 < S * S
    for p in L:
        extcols.append(
            [p[i][0] if i < len(p) else ZERO for i in range(115)] + [ZERO] * 3
        )
    M = list(zip(*extcols))
    assert len(M) == 118
    error = defect(precondition(M), M)
    print(
        "full D*Y_5+readout Jacobian with three constraint rows",
        len(M),
        "defect < 2^",
        power(error),
        flush=True,
    )
    assert error < S * S


if __name__ == "__main__" and sys.argv[1:] == ["--augmented"]:
    certify_augmented(
        json.loads(Path(__file__).with_name("bridge_augmented.json").read_text())
    )
    print("PASS")
elif __name__ == "__main__":
    source = (
        Path(sys.argv[1])
        if len(sys.argv) > 1
        else Path(__file__).with_name("bridge_centers.json")
    )
    data = json.loads(source.read_text(encoding="utf-8-sig"))
    assert len(data) == 6
    for k, entry in enumerate(data):
        certify(k, entry)
    print("PASS")
