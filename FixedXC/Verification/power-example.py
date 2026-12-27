#!/usr/bin/env python3
"""Exact local examples for the AI-assisted audit in power-audit.md.

Run with Python 3.8+ from any directory. No input files or packages required.
The 8,064 reconstructions exercise one rank-three transmission step. The two
counterexamples concern proposed shortcuts. The linear hash checks cover
small grids and selected keys at the actual arities. These finite checks
cannot certify the Ramsey extraction, the recursion, or a general theorem.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb


def check(condition, message):
    # Remain active under python -O.
    if not condition:
        raise AssertionError(message)


K = 32
Q = K**2
RESERVE = F(3, K)
BANDS, ROWS, COORDS = range(4), range(4), range(3)
FIBERS = ((0, 2), (1, 3))
WEIGHT = [[1 + (7 * (i + 1) + 11 * y) % 17 for y in ROWS] for i in BANDS]
GUARDS = (
    ((0, 11, 24, 39), (5, 17, 31, 47)),
    ((0, 16, 30, 42), (8, 23, 36, 47)),
)


def row(x):
    return (1, x, x*x)


def dot(u, v):
    return sum(x*y for x, y in zip(u, v))


def envelope(u, v, p, q):
    return [F(u[p], u[q]) * min(F(u[q], u[j]), F(v[q], v[j])) for j in COORDS]


def major(u, c):
    return max(COORDS, key=lambda j: u[j] * abs(c[j]))


def oriented(U, V, a, i, p, q):
    """The recipient uses the source endpoint facing its side."""
    if i < a:
        return p, envelope(U[a], V[a], p, q)
    return q, envelope(V[a], U[a], q, p)


def tests(xs):
    yield from ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1))
    for j, a in enumerate(xs):
        for b in xs[j:]:
            yield (a*b, a+b, 1)
        for b in xs[j:j+2]:
            yield (a*b, -a-b, 1)
        yield (a, 1, 0)
        yield (0, a, 1)
    lo, hi = xs[0], xs[-1]
    yield (-lo, 1, 0)
    yield (hi, -1, 0)
    yield (-lo*hi, lo+hi, -1)


def table(U, V, A, p, q, first, count):
    """Construct wide labels and peak representatives before any test."""
    def ratio(z):
        return F(z[q], z[p])

    L, R = list(map(ratio, U)), list(map(ratio, V))
    T = [list(map(ratio, rows)) for rows in A]
    pairs = list(combinations(BANDS, 2))
    up = all(Q * R[i]**2 <= L[i] * L[j] for i, j in pairs)
    down = all(Q * R[i] * R[j] <= L[j]**2 for i, j in pairs)
    check(up if first else down, "wrong buffer")
    # The adjacent coordinate ratios exercise one alternative exclusively.
    if q == p + 1:
        check(up != down, "test data no longer distinguish the two buffers")

    v, w = F(1), []
    for i in BANDS:
        if i:
            v *= K * R[i] / L[i]
        check(all(Q*L[i] <= t and Q*t <= R[i] for t in T[i]), "interior ratio")
        w.append([v * A[i][y][p] * (T[i][y] / R[i] if first else 1) for y in ROWS])
    for a, i in permutations(BANDS, 2):
        h, E = oriented(U, V, a, i, p, q)
        for y, z in product(ROWS, repeat=2):
            rho = w[i][y] / w[a][z]
            for j in COORDS:
                check(K * rho * A[a][z][j] * E[j] <= A[i][y][h], "wide cap")
                count["caps"] += 1

    scale, rep, normalized = [], [], []
    for i in BANDS:
        ratios = [WEIGHT[i][y] / w[i][y] for y in ROWS]
        rep.append([max(fiber, key=ratios.__getitem__) for fiber in FIBERS])
        scale.append([ratios[z] for z in rep[i]])
        normalized.append([WEIGHT[i][y] / scale[i][y % 2] for y in ROWS])
        check(all(0 < normalized[i][y] <= w[i][y] for y in ROWS), "peak bound")
    return w, scale, rep, normalized


def steady(u, v, x, h, c, d, count):
    """A steady generator and the three coordinate generators."""
    e = envelope(u, v, h, h)
    e[h] = 0
    kept = F(x[h], 2) - 2 * dot(x, e)
    pay = [c[j] - d[j] + 2 * e[j] * c[h] for j in COORDS]
    pay[h] -= F(c[h], 2)
    answer = kept * c[h] + dot(x, pay)
    check(all(2*d[j] <= abs(c[j]) for j in COORDS), "deduction too large")
    check(min(kept, c[h], *pay) >= 0, "negative steady entry")
    check(answer == dot(x, c) - dot(x, d), "steady identity")
    count["steady"] += 1
    return answer


def receiver(u, v, x, h, c, b, E, Z, count):
    """Pay for a scaled source row Z with a steady part and a correction."""
    d = [0, 0, 0]
    d[b] = RESERVE * abs(c[b])
    kept = steady(u, v, x, h, c, d, count)
    base = RESERVE * x[b] - dot(Z, E)
    pay = [E[j] * abs(c[b]) - c[j] for j in COORDS]
    check(min(base, *pay, *Z) >= 0, "negative correction entry")
    answer = kept + base * abs(c[b]) + dot(Z, pay)
    check(answer == dot(x, c) - dot(Z, c), "correction identity")
    return answer


def run_example(first, left, right):
    U = [row(Q**u) for u in left]
    V = [row(Q**u) for u in right]
    A = [[row(Q**u) for u in (l+1, l+2, r-2, r-1)] for l, r in zip(left, right)]
    xs = [x[1] for rows in A for x in rows]
    count = Counter()
    tables = {(p, q): table(U, V, A, p, q, first, count)
              for p, q in combinations(COORDS, 2)}

    for c in tests(xs):
        count["tests"] += 1
        f = [[dot(x, c) for x in rows] for rows in A]
        check(min(map(min, f)) >= 0, "inadmissible test")
        P = [major(u, c) for u in U]
        S = [major(v, c) for v in V]
        for i in BANDS:
            check(P[i] <= S[i] and (i == 0 or S[i-1] <= P[i]), "guard order")
            if P[i] == S[i]:
                for x in A[i]:
                    steady(U[i], V[i], x, P[i], c, (0, 0, 0), count)

        changes = [i for i in BANDS if P[i] < S[i]]
        count["multiple"] += len(changes) >= 2
        for a in changes:
            p, q = P[a], S[a]
            count["sources"] += 1
            count[f"{p}->{q}"] += 1
            w, scale, rep, norm = tables[p, q]
            # Leave half the available per-tag coefficient for the residual.
            coeff = [min(F(f[a][y], WEIGHT[a][y]) for y in fiber) / 2
                     for fiber in FIBERS]
            aux = [f[a][y] - WEIGHT[a][y] * coeff[y % 2] for y in ROWS]
            check(min(aux) >= 0, "negative source residual")
            for i in BANDS:
                if i != a and i in changes:
                    continue  # A second transmitter must use a different color.
                if i != a:
                    b, E = oriented(U, V, a, i, p, q)
                for y in ROWS:
                    tag = y % 2
                    main = norm[i][y] * scale[a][tag] * coeff[tag]
                    if i == a:
                        residual = aux[y]
                        count["source_zeros"] += f[a][y] == 0
                    else:
                        z = rep[a][tag]
                        rho = norm[i][y] / w[a][z]
                        Z = [rho * value for value in A[a][z]]
                        fixed = receiver(U[i], V[i], A[i][y], P[i], c, b, E, Z, count)
                        residual = fixed + rho * aux[z]
                    check(min(main, residual) >= 0 and main + residual == f[i][y],
                          f"transmission failed on test {c}, source {a}, row {(i,y)}")
                    count["positive_primary"] += main > 0
                    count["rows"] += 1

    expected = {"tests": 206, "sources": 302, "multiple": 100, "0->1": 118,
                "0->2": 68, "1->2": 116, "caps": 1728, "steady": 4912,
                "rows": 4032, "source_zeros": 50, "positive_primary": 3648}
    check(dict(count) == expected, f"coverage changed: {count}")
    print("First buffer" if first else "Second buffer",
          ", ".join(f"{key}={count[key]}" for key in expected))
    return count


def negative_examples():
    """Two false shortcuts. Both witnesses use rank-two rows (1, T)."""
    k = 18
    q = k**2
    L = [q**(4*i) for i in range(3)]
    R = [q**(4*i+3) for i in range(3)]
    T = [[q*l, q*q*l] for l in L]

    # No buffer. Both bounds on alpha[j] / alpha[i] coincide on adjacent
    # bands. With alpha[0] fixed, two middle rows force different alpha[2].
    check(all(q*L[i] <= min(T[i]) and q*max(T[i]) <= R[i] for i in range(3)),
          "interior separation")
    check(all(q*R[i] == L[i+1] for i in range(2)), "tight gaps")

    def forced_ratio(i, t):
        lower, upper = F(k*t, L[i+1]), F(t, k*R[i])
        check(lower == upper, "ratio not forced")
        return lower

    forced = [forced_ratio(0, t) * forced_ratio(1, T[2][0]) for t in T[1]]
    check(forced[0] != forced[1], "missing no-buffer contradiction")
    print("Negative 1 passed: without buffering, one ratio is forced to two values.")

    # Arbitrary representative. Source weights equal its wide weights.
    # Scaling the recipient at row 0 overshoots row 1. The peak succeeds.
    left, right = (1, q**7), (q**3, q**10)
    recv, src = (q, q**2), (q**8, q**9)
    check(q * right[0]**2 <= left[0] * left[1], "first buffer")
    check(right[0] < left[1] < q**8 < right[1], "source transition")
    recv_wide = [F(t, right[0]) for t in recv]
    src_wide = [F(k*t, left[1]) for t in src]
    weight = (1, q**5)
    f_src = [q**8 + t for t in src]
    f_recv = [q**8 + t for t in recv]
    coeff = min(F(y, w) for y, w in zip(f_src, src_wide))
    check(coeff == F((1+q)*q**6, k), "source coefficient")
    ratios = [y/w for y, w in zip(weight, recv_wide)]
    check(weight[1] * coeff / ratios[0] > f_recv[1], "missing overshoot")
    check(all(y * coeff / max(ratios) <= f for y, f in zip(weight, f_recv)),
          "peak also fails")
    print("Negative 2 passed: an arbitrary representative makes the residual negative.")


def line_code(i, point):
    """LinearHash.lean uses ordinary integer evaluation without reduction."""
    x, y = point
    return x + i*y


def check_linear_hash():
    grid = list(product(range(5), repeat=2))
    total = 0
    for r in range(1, 6):
        m = r*r + 1
        a = 8 * m*m * r*r
        z, t = m*a, a*a
        check(8*m*z*r*r == t, "lineArity budget")
        slopes = range(m)
        for point in grid + [(a-1, a-1), (0, a-1), (a-1, 0)]:
            check(all(0 <= line_code(i, point) < z for i in slopes), "lineCode range")
        for x, y in combinations(grid, 2):
            collisions = [i for i in slopes if line_code(i, x) == line_code(i, y)]
            check(len(collisions) <= 1, "two collisions for distinct points")

        def separating_slope(points):
            for i in slopes:
                if len({line_code(i, x) for x in points}) == len(points):
                    return i
            raise AssertionError(f"no separating slope for {points}")

        # Exhaust all subsets of the 5 by 5 subgrid, including the empty set.
        checked = 0
        for size in range(r+1):
            for subset in combinations(grid, size):
                separating_slope(subset)
                checked += 1
        check(checked == sum(comb(25, size) for size in range(r+1)), "subset count")
        total += checked

        # At the full side length a, each slope has its own colliding pair.
        # A translated r-point set forces the first r-1 slopes to fail together.
        for i in slopes:
            x, y = (a-1, a-2), (a-1-i, a-1)
            bad = [j for j in slopes if line_code(j, x) == line_code(j, y)]
            check(bad == [i], "wrong collision slope")
        base = a-r
        keys = [(base, a-1)] + [(base+i, a-2) for i in range(r-1)]
        check(separating_slope(keys) == r-1, "consecutive bad slopes")
        print(f"LinearHash r={r}: {checked} subsets, {m} targeted pairs, arity={t}")
    check(total == 86660, "linear hash coverage")
    return total


def main():
    total = Counter()
    for index, (left, right) in enumerate(GUARDS):
        total.update(run_example(index == 0, left, right))
    negative_examples()
    subsets = check_linear_hash()
    print(f"PASS: {total['rows']} reconstructions, {total['caps']} wide caps, "
          f"{total['steady']} steady checks, 2 counterexamples, {subsets} hash subsets.")


if __name__ == "__main__":
    main()
