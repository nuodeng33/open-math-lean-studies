"""Exact finite checks for the matrix-polynomial supplement, Python 3.10+.

Integer pairs are Gaussian integers. All scalar endpoints are fractions.
No project proof or implementation is imported.
"""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, pairwise, product
from math import comb, gcd


def check(condition, payload):
    if not condition:
        raise ValueError(payload)


# Fixed 3 by 3 matrices over Gaussian integers.
I = range(3)
ZERO = (0, 0)
ONE = (1, 0)
IMAG = (0, 1)


def mat(f):
    return tuple(tuple(f(i, j) for j in I) for i in I)


def diag(d):
    return mat(lambda i, j: (d[i], 0) if i == j else ZERO)


def star(a):
    return mat(lambda i, j: (a[j][i][0], -a[j][i][1]))


def times(x, u):
    return (x*u[0], x*u[1])


def combine(a, b, k):
    return mat(lambda i, j: tuple(x+k*y for x, y in zip(a[i][j], b[i][j])))


def mul(a, b):
    def entry(i, j):
        real = imag = 0
        for l in I:
            x, y = a[i][l]
            u, v = b[l][j]
            real += x*u - y*v
            imag += x*v + y*u
        return real, imag
    return mat(entry)


def hermitian_basis(complex_field):
    for i in I:
        yield mat(lambda a, b: ONE if a == b == i else ZERO)
    for i in I:
        for j in range(i):
            yield mat(lambda a, b: ONE if {a, b} == {i, j} else ZERO)
            if complex_field:
                yield mat(lambda a, b: IMAG if (a, b) == (i, j)
                          else (0, -1) if (a, b) == (j, i) else ZERO)


def rank(rows):
    # Integer row elimination with gcd reduction.
    pivot = 0
    for j in range(len(rows[0])):
        k = next((i for i in range(pivot, len(rows)) if rows[i][j]), None)
        if k is None:
            continue
        rows[pivot], rows[k] = rows[k], rows[pivot]
        for i in range(pivot + 1, len(rows)):
            a, b = rows[pivot][j], rows[i][j]
            r = [a*x-b*y for x, y in zip(rows[i], rows[pivot])]
            g = gcd(*r) or 1
            rows[i] = [x//g for x in r]
        pivot += 1
    return pivot


def slope(p, x, y):
    if x == y:
        return sum(i*a*x**(i-1) for i, a in enumerate(p) if i)
    q, rem = divmod(sum(a*(x**i-y**i) for i, a in enumerate(p)), x-y)
    check(rem == 0, (p, x, y))
    return q


def directional(p, a9, h):
    # Simultaneous Horner iteration for p(A) and Dp(A)H, where a9 = 9 A.
    value = diff = diag((0, 0, 0))
    scale = 1
    for c in reversed(p):
        scale *= 9
        diff = combine(mul(diff, a9), mul(value, h), 9)
        value = combine(mul(value, a9), diag((1, 1, 1)), c*scale)
    return diff, scale


def derivative_test():
    coefficients = [(0, 1), (0, 0, 0, 1), (0, -1, 0, 1), (0, -3, 0, 1),
                    (2, 5, 0, -5, 0, 1), (1, 5, -10, 10, -5, 1)]
    polynomials = [tuple(s*c for c in p) for p in coefficients for s in (1, -1)]
    polynomials += [(7,), (0, 1, 1)]
    frames = directions = singular = 0
    for complex_field in (False, True):
        h_basis = list(hermitian_basis(complex_field))
        ortho = ((1, 2, 2), (2, 1, -2), (2, -2, 1))
        # T/3 is orthogonal or unitary.
        t = mat(lambda i, j: times(ortho[i][j], IMAG if complex_field and i == 1 else ONE))
        adj = star(t)
        check(mul(adj, t) == diag((9, 9, 9)), t)
        for d in combinations_with_replacement(range(-2, 3), 3):
            a9 = mul(mul(t, diag(d)), adj)
            for p in polynomials:
                rows = []
                s = mat(lambda i, j: slope(p, d[i], d[j]))
                expected_rank = sum(s[i][i] != 0 for i in I)
                expected_rank += (1+int(complex_field))*sum(
                    s[i][j] != 0 for i in I for j in range(i))
                for h in h_basis:
                    out, scale = directional(p, a9, h)
                    check(out == star(out), (d, p, h, out))
                    frame = mul(mul(adj, h), t)
                    expected = mat(lambda i, j: times(scale*s[i][j], frame[i][j]))
                    check(mul(mul(adj, out), t) == expected, (d, p, h))
                    rows.append([c for row in out for a in row for c in a])
                    directions += 1
                check(rank(rows) == expected_rank, (d, p, expected_rank))
                frames += 1
                singular += expected_rank < len(h_basis)
    print("Derivative cases", frames, "directions", directions, "singular", singular)


def primitive(r, e):
    derivative = [F(1)]
    for j in range(1, r):
        out = [F(0)]*(len(derivative) + 2)
        for i, c in enumerate(derivative):
            out[i] += c*(j*j-e*e)
            out[i+1] -= 2*j*c
            out[i+2] += c
        derivative = out
    return [F(0)] + [c/(i+1) for i, c in enumerate(derivative)]


def evaluate(p, x):
    return sum(c*x**i for i, c in enumerate(p))


def turns(r, e):
    p = primitive(r, e)
    return [evaluate(p, i+s*e) for i in range(1, r) for s in (-1, 1)]


def intervals(values):
    if not values:
        return [(None, None)]
    return ([(None, values[0])] + [(min(x, y), max(x, y)) for x, y in pairwise(values)] +
            [(values[-1], None)])


def reflect(ranges):
    return [(None if b is None else -b, None if a is None else -a) for a, b in ranges]


def contains(interval, value, delta):
    a, b = interval
    return (a is None or a <= value+delta) and (b is None or value-delta <= b)


def strict_possible(word, ranges):
    # A strictly increasing choice exists in the open scalar intervals iff
    # every upper endpoint exceeds the largest lower endpoint seen so far.
    low = None
    for i in word:
        l, u = ranges[i]
        if l is not None and (low is None or low < l):
            low = l
        if u is not None and low is not None and u <= low:
            return False
    return True


def choices(points, ranges, words, delta):
    # Test a simultaneous nondecreasing list in the original closures,
    # with each entry at distance <= delta from the corresponding target.
    result = 0
    for i, word in enumerate(words):
        prior = None
        for x, letter in zip(points, word):
            l, u = ranges[letter]
            y = x - delta
            if l is not None:
                y = max(y, l)
            if prior is not None:
                y = max(y, prior)
            if y > x+delta or (u is not None and y > u):
                break
            prior = y
        else:
            result |= 1 << i
    check(result > 0, points)
    return result


def reduced(options):
    # Each target has a bit set of strategies. A subset is the harder requirement.
    keep = []
    for b in sorted(set(options), key=lambda x: (x.bit_count(), x)):
        if not any(a & b == a for a in keep):
            keep.append(b)
    return tuple(keep)


def bits(mask):
    while mask:
        x = mask & -mask
        yield x
        mask ^= x


def minimum(options):
    @lru_cache(None)
    def visit(tasks):
        if not tasks:
            return 0
        return 1 + min(visit(tuple(b for b in tasks if not b & a)) for a in bits(tasks[0]))
    return visit(reduced(options))


def sample_points(ranges, delta, radius):
    ends = {-radius, radius}
    for a, b in ranges:
        if a is not None and -radius <= a-delta <= radius:
            ends.add(a-delta)
        if b is not None and -radius <= b+delta <= radius:
            ends.add(b+delta)
    return sorted(ends | {(x+y)/2 for x, y in pairwise(sorted(ends))})


def scalar_count(points, ranges, delta):
    return minimum(sum(1 << i for i, iv in enumerate(ranges) if contains(iv, x, delta))
                   for x in points)


def cover_case(ranges, n, delta, radius):
    points = sample_points(ranges, delta, radius)
    tau = scalar_count(points, ranges, delta)
    words = [w for w in product(range(len(ranges)), repeat=n) if strict_possible(w, ranges)]
    original = reflect(ranges)
    check(all(strict_possible(w, ranges) == strict_possible(w[::-1], original)
              for w in product(range(len(ranges)), repeat=n)), (n, ranges))
    all_masks, boundary = [], []
    for y in combinations_with_replacement(points, n):
        mask = choices(y, ranges, words, delta)
        all_masks.append(mask)
        if y[0] == -radius or y[-1] == radius:
            boundary.append(mask)
    ball = comb(n+tau-1, n)
    interior = 0 if tau <= 2 else comb(n+tau-3, n)
    actual = minimum(all_masks), minimum(boundary)
    check(actual == (ball, ball-interior), (n, tau, delta, actual))
    return len(words), reduced(all_masks), reduced(boundary), ball, interior, len(all_masks)


def pairs(xs, ys, width):
    # An ordered pair of strategies gets index i * width + j.
    return [sum(y << ((a.bit_length()-1)*width) for a in bits(x)) for x in xs for y in ys]


def block_case(first, second):
    _, a, a_edge, k, i, _ = first
    m, b, b_edge, l, j, _ = second
    actual = minimum(pairs(a, b, m)), minimum(pairs(a_edge, b, m) + pairs(a, b_edge, m))
    check(actual == (k*l, k*l-i*j), (actual, k, l, i, j))
    return actual


def geometry_test():
    for e in (F(1, 10), F(6, 25)):
        values = turns(3, e)
        ranges = intervals(values)
        radius = F(2)
        tau = scalar_count(sample_points(ranges, F(0), radius), ranges, F(0))
        check(all(values[i] > values[i+1] for i in (0, 2)), e)
        print("r=3, epsilon", e, "M1 m1 M2 m2", *values,
              "separation m2-M1", values[3]-values[0], "tau", tau)
        check((tau == 3 and values[3] > values[0]) if e == F(1, 10)
              else (tau == 2 and values[3] < values[0]), values)
    tested = 0
    for r in range(1, 10):
        values = turns(r, F(1, 100))
        check(len(values) == 2*(r-1), r)
        ranges = intervals(values)
        lo = min(values)-1 if values else F(-1)
        hi = max(values)+1 if values else F(1)
        private = [lo] + [(values[2*i]+values[2*i+3])/2 for i in range(r-2)]
        if r > 1:
            private.append(hi)
        for i, z in enumerate(private):
            check([k for k, t in enumerate(ranges) if contains(t, z, 0)] == [2*i], (r, i))
            tested += 1
    print("Private witnesses", tested)


def coefficient_box():
    # A rational box around the displayed quintic. The calculus argument
    # translating these inequalities to all coefficients is in the report.
    e, width, eta, delta = F(1, 10), F(1, 1000), F(1, 10**7), F(1, 1000)
    p = primitive(3, e)
    derivative = [i*c for i, c in enumerate(p) if i]
    roots = [i+s*e for i in (1, 2) for s in (-1, 1)]
    check(p[-1] > eta and max(abs(x) for x in roots)+width < 3, p)
    error = eta*sum(i*3**(i-1) for i in range(1, 6))
    for root in roots:
        lo, hi = (evaluate(derivative, root+s*width) for s in (-1, 1))
        check(lo*hi < 0 and min(abs(lo), abs(hi)) > error, (root, lo, hi))
    check(min(y-x for x, y in pairwise(roots)) > 2*width, roots)
    check((roots[-1]-roots[0]+width)**3 < 2, roots)
    change = eta*sum(3**i for i in range(6))+2*width**2
    margin = delta+change
    ranges = intervals(turns(3, e))
    for i, z in enumerate((F(1), F(51, 50), F(26, 25))):
        for j, interval in enumerate(ranges):
            check(contains(interval, z, margin) == (j == 2*i), (z, j))
            if j == 2*i:
                check(all(contains(interval, z+s*margin, 0) for s in (-1, 1)), (z, j))
    print("Coefficient radius", eta, "derivative error", error, "value error", change,
          "private radius", delta)


def covering_test():
    radius = F(1)
    p = primitive(3, F(1, 10))
    v = [x-evaluate(p, F(3, 2)) for x in turns(3, F(1, 10))]
    families = [intervals([]), intervals([F(1, 3), F(-1, 3)]), intervals(v)]
    deltas = {F(0)}
    for switch in (F(2, 3), -v[0], 1+v[1]):
        deltas.update(switch+F(i, 10**6) for i in (-1, 0, 1))
    single = spectra = blocks = 0
    for delta in sorted(deltas):
        data = {}
        for family, ranges in enumerate(families):
            for sign, signed in ((1, ranges), (-1, reflect(ranges))):
                for n in (1, 2, 3):
                    result = cover_case(signed, n, delta, radius)
                    data[family, sign, n] = result
                    single += 1
                    spectra += result[-1]
        for n, family, m in ((1, 2, 2), (2, 2, 2), (2, 0, 1), (1, 1, 2)):
            found = block_case(data[2, 1, n], data[family, -1, m])
            blocks += 1
            if delta == 0:
                print("Mixed block dimensions", n, m, "second family", family,
                      "ball and sphere", *found)
    print("Single cases", single, "sorted spectra", spectra, "mixed block cases", blocks)


if __name__ == "__main__":
    derivative_test()
    geometry_test()
    coefficient_box()
    covering_test()
