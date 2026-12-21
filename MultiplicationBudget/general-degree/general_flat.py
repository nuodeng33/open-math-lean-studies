"""Exact spot checks for the split shifts in GENERAL-FLAT.md.

Integer schedules use aggregate sums, not arrays with exponentially many entries.
Small cases distinguish raw product degrees from degrees after subtraction.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import pairwise

from flint import nmod_mat, nmod_poly

if not __debug__:
    raise RuntimeError("enable assertions")


def schedule(t, m, margin):
    # t denotes the integer T in the proof, and margin is 8/nu.
    assert t == m.bit_length() - 1
    r = (int(F(m * t, 2) / (1 + margin) * F(5, 3))).bit_length() - 1
    D = F(m * t, 2 ** (r + 1)) / (1 + margin)
    assert F(3, 5) <= D < F(6, 5)
    k = (t**4 - 1).bit_length()
    q = 2**k
    S = 4 * q * q
    lam0 = max((16 - 8 * D) / 84, (9 - 4 * D) / 53)
    lam = F(-((-q * lam0) // 1), q)
    counts = {j: S // 2 ** (j + 1) for j in range(k)}
    counts[k] = S // q
    assert sum(counts.values()) == S
    assert all(x % (S // q) == 0 for x in counts.values())
    assert S % (2 * q) == 0
    avg = F(sum(j * v for j, v in counts.items()), S)
    assert avg == 1 - F(1, q)
    M = int(m * (1 - margin / (8 * t * t)) / (S * (r + 2 - 16 * lam - avg)))
    a = M * S
    A = [int((1 - j * lam) * a) for j in (7, 5, 3, 1)]
    A.extend(
        sum(v * M for j, v in counts.items() if j <= r - i) for i in range(4, r + 1)
    )
    n, g = [0], []
    d = A[0]
    for s, v in enumerate(A):
        e = 2 * n[s] + v
        if s:
            d += max(d, e)
            if s >= 3:
                assert d <= a * D * 2**s
        g.append((g[-1] if g else 0) + e)
        n.append(n[-1] + v)
        assert v % M == 0
    U = n[-1]
    assert U == a * (r + 1 - 16 * lam - avg)
    assert U + a <= m * (1 - margin / (8 * t * t))
    # Each actual subgroup contains a/q distinct chain sides. The profile is
    # constant except for the first three birth boundaries within a label.
    widths = {}
    bounds = {}
    begin = 0
    for j, count in counts.items():
        end = begin + count * M
        cuts = [begin] + [v for v in A[1:4] if begin < v < end] + [end]
        widths[j] = 0
        max_width = 0
        for lo, hi in pairwise(cuts):
            birth = next(s for s in range(1, 5) if lo < A[s])
            side = n[birth] + g[r - j] - g[birth - 1]
            assert lo % M == hi % M == side % M == 0
            widths[j] += (hi - lo) * side
            max_width = max(max_width, side)
        bounds[j] = a // q * max_width
        begin = end
    assert begin == a
    B = a * U + sum(widths.values())
    assert B == U**2 + a * U + (16 * lam - 84 * lam**2) * a * a
    buffer = 2 * D * a * 2 ** (r - k) / A[0]
    R = B + A[0] * (-(-buffer // 1))
    # Every subgroup of a given label has at least the full width of the
    # labels after it remaining. These inequalities cover both choices of Q.
    for j in range(-1, k + 1):
        z = max(0, j)
        if j >= 0 and j < k:
            assert sum(counts[i] for i in counts if i > j) == S // 2 ** (j + 1)
        remaining = sum(w for i, w in widths.items() if i > j)
        size = bounds[j] if j >= 0 else a * U
        d = D * a * 2 ** (r - z)
        assert d + size // M < R // 2 and 2 * d + size < R
        assert d <= remaining + R - B
        assert size % M == 0 and 2 * size // M < R
    print(
        "integer schedule:",
        t,
        "dyadic" if m == 2**t else "non-dyadic",
        "active constraint",
        3 if (16 - 8 * D) / 84 > (9 - 4 * D) / 53 else 2,
    )


P = 998244353
X = nmod_poly([0, 1], P)
ONE = X**0
ZERO = ONE - ONE
EPS = 7
DELTA = 13


def plus(A, B):
    ans = A.copy()
    for i, v in B.items():
        ans[i] = ans.get(i, ZERO) + v
    return ans


def times(A, b):
    return {i: v * b for i, v in A.items()}


def jets(a, da, b, db):
    return a * b, plus(times(da, b), times(db, a))


def geometric(x, m):
    if not m:
        return ONE, ZERO
    a, b = geometric(x, m // 2)
    aa, bb = a * a, (ONE + a) * b
    return (aa * x, bb + aa) if m % 2 else (aa, bb)


def qc(f):
    return {(0, 0, 0): f * ONE}


def qm(A, B):
    out = {}
    for u, v in A.items():
        for p, w in B.items():
            key = tuple(a + b for a, b in zip(u, p))
            out[key] = out.get(key, ZERO) + v * w
    return out


def small(r, M, seed, groups):
    # For each terminal chunk give two labels as integers (active)
    # or one-tuples (free). These small tests choose widths directly.
    counts = Counter()
    for group in groups:
        for row in group:
            for j in row:
                if isinstance(j, int):
                    counts[j] += M
    a = sum(counts.values())
    A = list(seed)
    A += [
        sum(sz for j, sz in counts.items() if r - j >= s)
        for s in range(len(seed), r + 1)
    ]
    assert all(v % M == 0 for v in A)
    assert max(A) == a
    n = [sum(A[:s]) for s in range(r + 2)]
    e = [2 * n[s] + A[s] for s in range(r + 1)]
    g = [sum(e[: s + 1]) for s in range(r + 1)]

    def birth(i):
        return next(s for s in range(1, r + 1) if i < A[s])

    def strip(s, i):
        j = i % n[s]
        b = i - j
        L = n[s] + b
        U = max(n[s + 1], L + n[s])
        assert U == e[s] - min(n[s], A[s] - b)
        return L, U, j

    values = [X**i for i in range(A[0])]
    derivatives = [{} for _ in values]
    nodes = []
    # Independently generate the coefficients of the calibration polynomial
    # using formal variables for X^M, X^l, 2^l and EPS^((r+1)l).
    formal = [{(1, 0, 0): X**i} for i in range(A[0] // M)]
    nv = 0

    def inject(s, skip=None):
        nonlocal nv
        active = values[: n[s]]
        if skip is not None:
            active = active[:skip] + active[skip + 1 :]
        nv += len(active)
        return dict(enumerate(active, nv - len(active)))

    open_strips = set()
    direct_controls = []
    for s in range(1, r + 1):
        layer = []
        for i in range(A[s]):
            L, U, j = strip(s, i)
            if i >= n[s]:
                open_strips.add((s, i // n[s]))
            old = s > birth(i)
            T, dT = nodes[-1][i] if old else (ZERO, {})
            skip = n[s - 1] + i if old else None
            B = X**L + (DELTA * pow(2, i, P) % P) * X**U
            lv = B + EPS * T
            dl = plus(times(dT, EPS), inject(s, skip))
            # Vary the coefficient of X^U in both occurrences of B.
            alpha = nv
            direct_controls.append(nv)
            dl[alpha] = X**U
            nv += 1
            rv = X ** e[s] + values[j]
            dr = plus(derivatives[j], inject(s))
            v, dv = jets(lv, dl, rv, dr)
            dv[alpha] -= X ** (U + e[s])
            assert dv[alpha] == X**U * values[j]
            layer.append((v - B * X ** e[s], dv))
            if i % M == 0:
                mask = formal[j // M]
                prev = formal[(n[s - 1] + i) // M] if old else {}
                B0 = {
                    (0, 0, 0): X ** (L // M),
                    (0, 1, 0): (DELTA * pow(2, i, P) % P) * X ** (U // M),
                }
                formal.append(
                    plus(
                        qm(B0, mask),
                        qm(times(prev, EPS), plus(qc(X ** (e[s] // M)), mask)),
                    )
                )
        nodes.append(layer)
        values.extend(v for v, dv in layer)
        derivatives.extend(dv for v, dv in layer)
    starts = {}
    h = 0
    for j in sorted(counts):
        starts[j] = h
        h += counts[j]
    holes = []
    used_offsets = []
    nonzero_cross = False
    uncorrected_degree = 0
    P0 = P1 = ZERO
    B = 0
    DOUT = {}
    for chunk in groups:
        p = 0
        builds = []
        for task in chunk:
            pair = []
            for j in task:
                free = isinstance(j, tuple)
                if free:
                    j = j[0]
                h = r - j
                if free:
                    pair.append((None, h, p))
                    p += n[h + 1]
                else:
                    i = starts[j]
                    starts[j] += M
                    pair.append((i, h, p))
                    p += n[birth(i)] + g[h] - g[birth(i) - 1]
            builds.append(pair)
        L = p
        # Use inner and outer shifts. These tiny examples do not use the
        # asymptotic degree cap, so choose a split directly.
        offset = (B // (2 * M)) * M
        outer = B - offset
        used_offsets.append((offset, outer))
        y = X**L
        fixed = {}
        F = [(ZERO, {}) for _ in range(M)]
        for pair in builds:
            projected = []
            for i, h, p in pair:
                if i is None:
                    projected.append({})
                    continue
                for s in range(birth(i), h + 1):
                    _, top, gap = strip(s, i)
                    K = B + p + top + gap + g[h] - g[s]
                    holes.extend(K + l * (1 + L) for l in range(M))
                scale = pow(EPS, 1 + (r + 1) * i, P)
                val = formal[(n[h] + i) // M]
                projected.append(qm(val, {(0, 0, 1): ONE * scale}))
            p, q = offset + pair[0][2], offset + pair[1][2]
            fixed = plus(
                fixed,
                plus(
                    times(projected[0], X ** (p // M)),
                    times(projected[1], X ** (q // M)),
                ),
            )
            fixed = plus(fixed, qm(*projected))
            for l in range(M):
                sides = []
                for i, h, _ in pair:
                    if i is None:
                        sides.append((ZERO, inject(h + 1)))
                    else:
                        scale = pow(EPS, 1 + (r + 1) * (i + l), P)
                        val, dv = nodes[h - 1][i + l]
                        sides.append(
                            (
                                scale * val,
                                plus(times(dv, scale), inject(h + 1, n[h] + i + l)),
                            )
                        )
                (v, dv), (w, dw) = sides
                z, dz = jets(X**q + v, dv, X**p + w, dw)
                uncorrected_degree = max(uncorrected_degree, z.degree())
                nonzero_cross |= bool((v * w).degree() >= 0)
                assert z - X ** (p + q) == X**p * v + X**q * w + v * w
                F[l] = (F[l][0] + z - X ** (p + q), plus(F[l][1], dz))
        for (u, v, w), f in fixed.items():
            fz = sum((int(val) * X ** (M * i) for i, val in enumerate(f) if val), ZERO)
            P0 += (
                X**outer
                * fz
                * geometric(
                    (pow(2, v, P) * pow(EPS, w * (r + 1), P) % P) * X**u * y, M
                )[1]
            )
        for l, (f, df) in enumerate(F):
            P1 += X ** (outer + l * L) * f
            DOUT = plus(DOUT, times(df, X ** (outer + l * L)))
        B += M * L
    assert P0 == P1
    assert len(set(holes)) == len(holes) == n[-1] - A[0]
    assert min(holes) >= 0 and max(holes) < B
    assert nv == B == len(DOUT)
    assert len(direct_controls) == len(holes)
    # The old restricted minor is kept as an independent check. The new
    # square matrix uses every row, with no final correction polynomial.
    H = set(holes)
    old_rows = [j for j in range(B) if j not in H]
    C = set(direct_controls)
    reduced = nmod_mat(
        [[int(DOUT[i][j]) for j in old_rows] for i in range(B) if i not in C], P
    )
    assert reduced.rank() == len(old_rows)
    full = nmod_mat([[int(DOUT[i][j]) for j in range(B)] for i in range(B)], P)
    assert full.rank() == B
    assert any(x and y for x, y in used_offsets)
    assert nonzero_cross
    print(
        "example a =",
        a,
        "offsets",
        used_offsets,
        "raw degree",
        uncorrected_degree,
        "reduced rank",
        len(old_rows),
        "full rank",
        B,
        "later strips",
        sorted(open_strips),
    )


if __name__ == "__main__":
    for root in (16, 18, 20, 22, 24, 28, 32, 40, 48):
        t = root * root
        schedule(t, 2**t, F(8, root))
        # A non-dyadic m with the same floored t, for the integer bounds.
        schedule(t, 3 * 2 ** (t - 1), F(8, root))
    small(4, 1, [1, 2, 3], [[((0,), (0,)), ((0,), (0,))], [(0, 0)], [(1, 1)]])
    small(
        6, 1, [1, 3, 6, 7], [[((0,), (0,))] * 4, [(0, 0), (0, 0)], [(1, 1)], [(2, 2)]]
    )
    small(5, 2, [2, 4, 6], [[((0,), (0,)), ((0,), (0,))], [(0, 0)], [(1, 1)]])
